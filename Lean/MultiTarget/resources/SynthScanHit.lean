import SynthScanWalk
import QOracle
import MatRowOwner

/-! Reversible comparison on a loaded expansion row. Resolve the digest
owner in the live digest bank and route both the key and its cached matrix.
After testing the two tag bits, digest, and salt, run the comparison again
to clear the temporary body bit. -/

namespace Frodo.Security.SeedOnly.UniformGate.SynthScan
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {m a u c : ℕ} {I : Type} [Fintype I]

open Arithmetic
open MatrixOracle (encrypt fromRow)
open RowCheck (SlotRow unpack tags tagWidth compareLive compareLive_eq)

variable [NeZero u] (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
  (dg : Fin u → Field p) (i : Fin u) (ct : Body p) (s : Salt p)

abbrev View (p : Profile) (u c : ℕ) :=
  Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p)

def testBound (p : Profile) (u : ℕ) :=
  2*u*(8*p.secBytes) + (2*MatrixOracle.Cached.routedGates p u + (8*tagWidth p+1))

structure Test (p : Profile) where
  flag : Bool
  body : Bool
  tag : Bits (tagWidth p)
  digest : Field p
  work : ℕ

def test (o : Option (SlotRow p)) (ans : Bits (rowBits p)) (b : Bool) : Test p :=
  let x := unpack p o
  let cmp := MatrixOracle.Cached.route keys A dg x.2.1 (Arithmetic.response p ans) ct
  let a := cmp false (Owner.hot i)
  let d := QSelected.fetchBytes dg (Owner.hot i) (QSelected.zero _)
  let t := compareLive (tags p x.1) (tags p (true,true,d,s)) a.bit b
  let r := cmp a.bit (Owner.hot i)
  let clean := QSelected.fetchBytes dg (Owner.hot i) d
  ⟨t.1,r.bit,t.2.1,clean,2*u*(8*p.secBytes)+(a.work+t.2.2.2+r.work)⟩

theorem test_exact (o : Option (SlotRow p)) (ans : Bits (rowBits p)) (b : Bool) :
    let j := Wire.digestOwner p dg (dg i)
    let x := unpack p o
    let t := test keys A dg i ct s o ans b
    t.flag = (b ^^ (decide (ct = fromRow (A j) (keys j) x.2.1 (Arithmetic.response p ans)) &&
      decide (tags p x.1 = tags p (true,true,dg i,s)))) ∧
    t.body = false ∧ t.tag = PortGate.blank _ ∧ t.digest = QSelected.zero _ ∧
    t.work ≤ testBound p u := by
  intro j x t
  unfold t test
  dsimp only
  rw [QSelected.fetchBytes_inv,QSelected.fetchBytes_zero,compareLive_eq,
    MatrixOracle.Cached.route_eq,MatrixOracle.Cached.route_eq]
  rw [Bool.false_xor,Bool.xor_self]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · apply congrArg (fun v => b ^^ v)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,j,x]
  have bnd (d : Bool) := MatrixOracle.Cached.compare_cost x.2.1 (Arithmetic.response p ans) ct d
    (MatrixOracle.Cached.initial (A j) (keys j) (Arithmetic.zeroBody p))
  unfold testBound MatrixOracle.Cached.routedGates
  have h₀ := bnd false
  have h₁ := bnd (decide (ct = fromRow (A j) (keys j) x.2.1 (Arithmetic.response p ans)))
  dsimp only [j,x] at h₀ h₁
  omega

/-- The implementation on the live flag uses the comparator itself as
the XOR, so no additional temporary result or separate copy is needed. -/
theorem test_target (o : Option (SlotRow p)) (ans : Bits (rowBits p)) (b : Bool) :
    (test keys A dg i ct s o ans b).flag = (b ^^ (test keys A dg i ct s o ans false).flag) := by
  rw [(test_exact keys A dg i ct s o ans b).1,(test_exact keys A dg i ct s o ans false).1,
    Bool.false_xor]

/-- Using the inverse traversal on already loaded flags does not change
the arithmetic bill. -/
theorem test_work (o : Option (SlotRow p)) (ans : Bits (rowBits p)) (b : Bool) :
    (test keys A dg i ct s o ans b).work = (test keys A dg i ct s o ans false).work := by
  simp only [test,compareLive_eq]

theorem row_action (T : Table p) (V : View p u c)
    (henc : ∀ m r, V.enc (V.pk i) m r =
      encrypt (A (Wire.digestOwner p V.pk (V.pk i))) T
        (keys (Wire.digestOwner p V.pk (V.pk i))) m r)
    (o : Option (SlotRow p)) :
    (test keys A V.pk i ct s o (publicCode p (.inr (T .enc (unpack p o).2.2))) false).flag =
      SparseDB.checkRow (SparseDB.matchRow V i ct s) o := by
  rw [(test_exact ..).1,Arithmetic.response_eq,Bool.false_xor]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,(tags p).injective.eq_iff]
  cases o with
  | none => simp [unpack,SparseDB.checkRow]
  | some r =>
    obtain ⟨⟨d,m,t⟩,r⟩ := r
    cases r with
    | none => simp [unpack,SparseDB.checkRow]
    | some r =>
      simp only [unpack,SparseDB.checkRow,Option.elim,SparseDB.matchRow,
        Prod.mk.injEq,decide_eq_true_eq,true_and]
      by_cases h : d = V.pk i
      · subst d
        rw [henc]
        simp [MatrixOracle.encrypt,eq_comm,and_comm]
      · simp [h]

abbrev Rows (p : Profile) (m : ℕ) := Fin m → Option (SlotRow p)
def seeds (rows : I → Rows p m) (x : I) (k : Fin m) : Seed p := (unpack p (rows x k)).2.2

variable (digests : I → Fin u → Field p) (who : I → Fin u)
  (body : I → Body p) (salt : I → Salt p) (rows : I → Rows p m)

def flags (x : I) (k : Fin m) (ans : Bits (rowBits p)) : Bool :=
  (test keys A (digests x) (who x) (body x) (salt x) (rows x k) ans false).flag

theorem mark_target (k : Fin m) (z : Shared.Address p) (ans : Bits (rowBits p))
    (b : Bits m) (dst : Val a → Bool) (x : I) :
    mark (p:=p) k (fun y => flags keys A digests who body salt rows y k)
      (((z,ans),b),dst,x) =
    (((z,ans),Function.update b k (test keys A (digests x) (who x)
      (body x) (salt x) (rows x k) ans (b k)).flag),dst,x) := by
  apply congrArg (fun f => (((z,ans),f),dst,x))
  funext j
  by_cases h : j = k
  · subst j
    rw [Function.update_self,test_target]
    simp [flip,QROM.wordXor,flags]
  · simp [flip,QROM.wordXor,h]

theorem hits (T : Table p) (x : I) (V : View p u c) (hpk : digests x = V.pk)
    (henc : ∀ msg seed, V.enc (V.pk (who x)) msg seed =
      encrypt (A (Wire.digestOwner p V.pk (V.pk (who x)))) T
        (keys (Wire.digestOwner p V.pk (V.pk (who x)))) msg seed) (k : Fin m) :
    hit (seeds rows) (flags keys A digests who body salt rows) T x k =
      SparseDB.checkRow (SparseDB.matchRow V (who x) (body x) (salt x)) (rows x k) := by
  rw [hit,flags,hpk]
  exact row_action keys A (who x) (body x) (salt x) T V henc (rows x k)

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan

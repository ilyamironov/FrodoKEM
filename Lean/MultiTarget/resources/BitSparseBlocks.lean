import BitSparseLayout
import RouteGenerated

/-! # A sparse target for the adaptive tape

The constructor starts with a blank tape and requests two local checks:
agreement only on the output coordinates within one cell of the query
bound, and the marked bit at occupied input coordinates. The checks need
no clauses for larger databases, even during interruptible clock sweeps.
The instantiated command streams are in BitSparseActions.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Simulation PrivateCoins MatrixOracle Routed Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open RewindAmplify Control.Structural
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 550
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w q k d : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (cx : Address (Derive p) (addressWidth p))

/-- The old sparse table reserved the full derivation domain as padding.
This is the exact saving on that bank, independently of the different
changes to the oracle ports and detector workspace. -/
theorem old_inner (p : Profile) (w q k : ℕ) :
    Joint.innerWidth p w q k = width p w q k +
      2^(addressWidth p) * (addressWidth p + 8*p.seedSEBytes + 2) := by
  have hc : Fintype.card (Derive p) = 2^(addressWidth p) :=
    (Fintype.card_congr (addressIndex p)).trans (Fintype.card_fin _)
  unfold Joint.innerWidth width Physical.extra tableWidth
  rw [hc]
  ring

theorem initialized (h : Tape p) (T : Table p) (w q k : ℕ) (le : d ≤ 2*q) :
    prepared (Assembly.gate h T (block ([] : Ops p (width p w q k)))) (initial p _) =
      (frame cx w q k le).pack
        (Control.blank (emptyEntry p w) (Branch.put (Classical.arbitrary (Field p))
          (emptyInit (EuclideanSpace.single (Source.blank p w false) 1))) d) := by
  rw [← Prep.bank_empty]
  refine Eq.trans ?_ (congrArg (frame cx w q k le).pack
    (Joint.single_blank (emptyEntry p w) (Classical.arbitrary (Field p)) (Source.blank p w false)
      (fun _ => none : DB (Derive p) (Seed p)) d).symm)
  erw [Layout.single,frame,start_blank]
  rfl

structure Code (p : Profile) (w q k : ℕ) where
  step : Pass → ℕ → Ops p (width p w q k)
  read : Option ℕ → Ops p (width p w q k)

def pieces (g : Code p w q k) : Pieces p (width p w q k) :=
  ⟨[],g.step,g.read,fun _ => Fin.last _⟩

structure LocalChecks (r : Joint.Run p u c w q) (m : GHS5.Slot u c → Field p)
    (h : Tape p) (T : Table p) (g : Code p w q k) : Prop where
  step : ∀ b, Ready (q+q) b → ∀ j, j < 4*q → ∀ x,
    live (SparseDB.right SparseDB.weight) r.tree r.height (2*(q+q)) b j x →
      ∀ y, Physical.cost p w r.height y ≤ 2*(q+q)+1 →
        Assembly.gate h T (block (g.step b j))
          ((frame cx w q k r.fits).pack (EuclideanSpace.single x 1))
          ((frame cx w q k r.fits).label y) =
          (tick r.tree r.height b j).eval (emptyEntry p w) (EuclideanSpace.single x 1) y
  read : ∀ i : Option (Fin (q+q)), ∀ x, Physical.cost p w r.height x ≤ 2*(q+q) →
    ∀ y, prepared (Assembly.gate h T (block (g.read (i.map Fin.val))))
      ((frame cx w q k r.fits).label x) y ≠ 0 →
        (y.2 (Fin.last _) = true ↔ test m r.tree r.height (i.map Fin.val) x)

theorem elementary (r : Joint.Run p u c w q) (m : GHS5.Slot u c → Field p)
    (h : Tape p) (T : Table p) (g : Code p w q k)
    (valid : SparseDB.Valid (SparseDB.right SparseDB.weight) r.tree)
    (ok : LocalChecks cx r m h T g) :
    Elementary (frame cx w q k r.fits) h T m r.tree
      (Branch.put (Classical.arbitrary (Field p))
        (emptyInit (EuclideanSpace.single (Source.blank p w false) 1)))
      (pieces g) (q+q) (4*q) (emptyEntry p w) := by
  refine ⟨initialized cx h T w q k r.fits,?_,?_⟩
  · intro b ready j depth x liveX
    exact local_column (frame cx w q k r.fits) (enlarged cx w q k r.fits).faithful
      r.tree (emptyEntry p w) b j valid x liveX _ (ok.step b ready j depth x liveX)
  · intro i x hx y hy
    rw [probeBit_mem]
    exact ok.read i x hx y hy

variable {users work : ℕ → ℕ} (a : Source.Family p users work)
  (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]
  (z : Packet p (users n) cap)

theorem valid (h : Tape p) (T : Table p) :
    SparseDB.Valid (SparseDB.right SparseDB.weight) (Joint.programs a n cap z h T).tree := by
  have paired := Source.Adaptive.paired a n cap z.1.keys T (splitTape p h).1
  rw [Source.Adaptive.generated] at paired
  exact SparseDB.lower_valid _ _ (SparseDB.realize_valid _ paired [])

abbrev Output (p : Profile) (users caps work scratch : ℕ → ℕ) (a : Source.Family p users work) :=
  ∀ n, Packet p (users n) (caps n) → Code p (work n) (a.uniform.time n) (scratch n)

variable {caps scratch : ℕ → ℕ} (out : Output p users caps work scratch a)
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]

def blocks : Blocks p users caps (fun n => width p (work n) (a.uniform.time n) (scratch n)) :=
  fun i v => pieces (out i v)

def CorrectAt (i : ℕ) := ∀ v h T,
  LocalChecks cx (Joint.programs a i (caps i) v h T) v.1.candidate h T (out i v)

theorem checked {X : Type} (base : X → Ietf.Primitives) (i : ℕ)
    (ok : CorrectAt cx a out i) : Checked a (blocks a out) base i := by
  intro x v s aux body m
  let z : Wire.PublicData p (users i) (caps i) :=
    ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,body,m⟩
  let A := MatrixOracle.registered (ofBase p (base x)) z.keys
  let h := (splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)
  let T := (v (0,0)).2.1
  let r := Joint.programs a i (caps i) (z,A) h T
  have low : Lowered ((splitTape p h).1 ∘ z.keys) z.fallback
      (MatrixOracle.reencrypt A z.keys (splitTape p h).1 T) TwoMarks.pad
      (Wire.emit (splitTape p h).1 (Parallel.compile ((a.strategy i T).play z.keys))
        (Hist.empty (limit:=caps i))) ((a.strategy i T).initial z.keys)
      z.salt ((splitTape p h).2.1,(splitTape p h).2.2,z.pads) z.body h T z.candidate
      (pieces (out i (z,A))) (a.uniform.time i) (depth a i) :=
    ⟨frame cx (work i) (a.uniform.time i) (scratch i) r.fits,
     elementary cx r z.candidate h T _ (valid a i (caps i) (z,A) h T) (ok (z,A) h T)⟩
  unfold h A at low
  rw [Equiv.apply_symm_apply] at low
  dsimp only at low
  rw [MatrixOracle.reencrypt_eq] at low
  exact low

theorem corresponds (printer : Printer a (blocks a out))
    {X : Type} (base : X → Ietf.Primitives) (i : ℕ) (ok : CorrectAt cx a out i) :
    MatrixOracle.Corresponds a (schedule a (blocks a out) printer) base i :=
  Routed.corresponds a (blocks a out) base i printer (checked cx a out base i ok)

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse

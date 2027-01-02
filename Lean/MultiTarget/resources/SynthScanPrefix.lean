import SynthScanHit

/-! A forward sweep of reversible prefix gates, controlled copies of each
address bit, then the inverse prefix computation. The stored hits are
unchanged. No test is needed to skip over padding. -/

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

open Arithmetic.QExtract (firstFlag flag_eq)
open RowCheck (SlotRow)

structure Copy (a : ℕ) where
  answer : Val a → Bool
  scratch : List Bool
  work : ℕ

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)

def spread : (m : ℕ) → Rows p m → Bits m → Bool → (Val a → Bool) → Copy a
  | 0,_,_,_,dest => ⟨dest,[],0⟩
  | m+1,rows,b,prior,dest =>
    let f := firstFlag prior (b 0)
    let next := f ^^ prior
    let dst := fun j => dest j ^^ (f && value cx.encode ((rows 0).map Prod.fst) j)
    let y := spread m (fun i => rows i.succ) (fun i => b i.succ) next dst
    let tmp := next ^^ prior ^^ (prior && b 0) ^^ b 0
    ⟨y.answer,tmp :: y.scratch,3+(a+1)+y.work+3⟩

theorem spread_cost (rows : Rows p m) (b : Bits m) (prior : Bool) (dst : Val a → Bool) :
    let y := spread cx m rows b prior dst
    y.scratch = List.replicate m false ∧ y.work = m*(a+7) := by
  induction m generalizing prior dst with
  | zero => simp [spread]
  | succ m ih =>
    simp only [spread,(flag_eq prior (b 0)).2.2,List.replicate_succ,
      (ih _ _ _ _).1,(ih _ _ _ _).2,Nat.succ_mul]
    exact ⟨trivial, by omega⟩

theorem spread_action (rs : List (SlotRow p)) (rows : Rows p m)
    (P : Derive p → Seed p → Bool) (b : Bits m) (prior : Bool) (dst : Val a → Bool)
    (hr : ∀ k, rows k = (rs.drop k.val).head?)
    (hb : ∀ k, b k = SparseDB.checkRow P (rows k)) :
    (spread cx m rows b prior dst).answer = (SparseDB.sweep cx P 0 m rs prior dst).answer := by
  induction m generalizing rs prior dst with
  | zero => rfl
  | succ m ih =>
    have head : rows 0 = rs.head? := by simpa using hr 0
    have tail (k : Fin m) : rows k.succ = (rs.tail.drop k.val).head? := by
      rw [hr,← List.drop_one,List.drop_drop,Nat.add_comm 1,Fin.val_succ]
    simp only [spread,SparseDB.sweep]
    rw [ih rs.tail (fun i => rows i.succ) (fun i => b i.succ) _ _ tail (fun i => hb i.succ)]
    rw [(flag_eq prior (b 0)).2.1,(flag_eq prior (b 0)).1,hb,head]
    rfl

theorem spread_xor (rows : Rows p m) (b : Bits m) (prior : Bool) (dst add : Val a → Bool) :
    (spread cx m rows b prior (fun j => add j ^^ dst j)).answer =
      fun j => add j ^^ (spread cx m rows b prior dst).answer j := by
  induction m generalizing prior dst with
  | zero => rfl
  | succ m ih =>
    simp only [spread,Bool.xor_assoc]
    exact ih _ _ _ _

def mask (rows : I → Rows p m) (x : I) (b : Bits m) : Val a → Bool :=
  (spread cx m (rows x) b false (fun _ => false)).answer

theorem write_spread (rows : I → Rows p m) (x : I) (b : Bits m)
    (port : PortT p) (dst : Val a → Bool) :
    write (p:=p) (mask cx rows) ((port,b),dst,x) =
      ((port,b),(spread cx m (rows x) b false dst).answer,x) := by
  have h := spread_xor cx (rows x) b false (fun _ => false) dst
  simp only [Bool.xor_false] at h
  exact congrArg (fun v => ((port,b),v,x)) h.symm

theorem mask_action (rows : I → Rows p m) (x : I) (b : Bits m)
    (V : View p u c) (who : Fin u) (ct : Body p) (salt : Salt p) {Z : Type} [Fintype Z] (z : Z)
    (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ m)
    (hr : ∀ k, rows x k = ((QuantumSparseStorage.encode db).val.drop k.val).head?)
    (hb : ∀ k, b k = SparseDB.checkRow (SparseDB.matchRow V who ct salt) (rows x k)) :
    mask cx rows x b = value cx.encode (Transport.select V who ct salt (z,db)) := by
  rw [mask,spread_action cx _ _ _ _ _ _ hr hb,
    SparseDB.sweep_answer _ _ _ _ _ cap,SparseDB.select_eq V who ct salt z db]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan

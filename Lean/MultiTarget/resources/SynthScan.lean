import SynthScanPrefix
import SynthScanSlot

/-! Selected-address instruction for a bit-packed sparse table. All local
operations are independent of the shared table. Dummy and empty cells run
the same lookup pair as occupied cells. The adjoint sweep releases all
flags and the address and response banks. -/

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

open MatrixOracle (encrypt)
variable [LinearOrder (Derive p)] [NeZero u] (cx : Address (Derive p) a)
  (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
  (dg : I → Fin u → Field p) (who : I → Fin u) (ct : I → Body p) (salt : I → Salt p)
  (rows : I → Rows p m)

/-- Stop after copying the selected address. A caller can leave the hits
live across a history update and use the adjoint to erase them. -/
def probe : Shared.Circuit p (Work p m a I) :=
  let g := gather (a:=a) (seeds rows) (flags keys A dg who ct salt rows) (List.finRange m)
  let f := mask cx rows
  .seq g (.fixed (invert (write (p:=p) f) (write_inv f)))

theorem probe_charge (q l : ℕ) :
    (probe cx keys A dg who ct salt rows).charge q l = 2*m*q + (3*m+2)*l := by
  simp only [probe,Shared.Circuit.charge]
  rw [gather_charge,List.length_finRange]
  ring

theorem probe_apply (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool) (x : I)
    (V : View p u c) (hpk : dg x = V.pk)
    (henc : ∀ msg seed, V.enc (V.pk (who x)) msg seed =
      encrypt (A (Wire.digestOwner p V.pk (V.pk (who x)))) T
        (keys (Wire.digestOwner p V.pk (V.pk (who x)))) msg seed)
    {Z : Type} [Fintype Z] (z : Z) (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ m)
    (hrows : ∀ k, rows x k = ((QuantumSparseStorage.encode db).val.drop k.val).head?) :
    (probe cx keys A dg who ct salt rows).run T ψ
      ((idle p,hit (seeds rows) (flags keys A dg who ct salt rows) T x),dst,x) =
      ψ (zero p m,(fun j => dst j ^^ value cx.encode
        (Transport.select V (who x) (ct x) (salt x) (z,db)) j),x) := by
  simp only [probe,Shared.Circuit.run,LinearIsometryEquiv.trans_apply]
  rw [invert_apply]
  simp only [write]
  rw [gather_clear,mask_action cx rows x _ V (who x) (ct x) (salt x) z db cap hrows
    (hits keys A dg who ct salt rows T x V hpk henc)]

def plan : Shared.Circuit p (Work p m a I) :=
  emit (seeds rows) (flags keys A dg who ct salt rows) (mask cx rows)

theorem plan_charge (q l : ℕ) :
    (plan cx keys A dg who ct salt rows).charge q l = 4*m*q + (6*m+3)*l :=
  emit_charge ..

theorem plan_queries : (plan cx keys A dg who ct salt rows).queries = 4*m := by
  rw [Shared.Circuit.queries,plan_charge]
  simp

theorem plan_locals : (plan cx keys A dg who ct salt rows).locals = 6*m+3 := by
  rw [Shared.Circuit.locals,plan_charge]
  simp

theorem plan_apply (T : Table p) (ψ : State (Work p m a I)) (dst : Val a → Bool) (x : I)
    (V : View p u c) (hpk : dg x = V.pk)
    (henc : ∀ msg seed, V.enc (V.pk (who x)) msg seed =
      encrypt (A (Wire.digestOwner p V.pk (V.pk (who x)))) T
        (keys (Wire.digestOwner p V.pk (V.pk (who x)))) msg seed)
    {Z : Type} [Fintype Z] (z : Z) (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ m)
    (hrows : ∀ k, rows x k = ((QuantumSparseStorage.encode db).val.drop k.val).head?) :
    (plan cx keys A dg who ct salt rows).run T ψ (zero p m,dst,x) =
      ψ (zero p m,(fun j => dst j ^^ value cx.encode
        (Transport.select V (who x) (ct x) (salt x) (z,db)) j),x) := by
  rw [plan,emit_apply,mask_action cx rows x _ V (who x) (ct x) (salt x) z db cap hrows
    (hits keys A dg who ct salt rows T x V hpk henc)]

/-- The oracle equation is needed only on the chosen digest. This allows
equal digests, using exactly the representative chosen by digestOwner. -/
theorem plan_blank (T : Table p) (ψ : State (Work p m a I)) (x : I)
    (V : View p u c) (hpk : dg x = V.pk)
    (henc : ∀ msg seed, V.enc (V.pk (who x)) msg seed =
      encrypt (A (Wire.digestOwner p V.pk (V.pk (who x)))) T
        (keys (Wire.digestOwner p V.pk (V.pk (who x)))) msg seed)
    {Z : Type} [Fintype Z] (z : Z) (db : QuantumChallengeCell.DB (Derive p) (Seed p))
    (cap : (QuantumSparseStorage.encode db).val.length ≤ m)
    (hrows : ∀ k, rows x k = ((QuantumSparseStorage.encode db).val.drop k.val).head?) :
    (plan cx keys A dg who ct salt rows).run T ψ (zero p m,(fun _ => false),x) =
      ψ (zero p m,value cx.encode (Transport.select V (who x) (ct x) (salt x) (z,db)),x) := by
  rw [plan_apply cx keys A dg who ct salt rows T ψ _ x V hpk henc z db cap hrows]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.SynthScan

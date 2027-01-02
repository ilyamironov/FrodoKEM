import JointTape
import JoinExtend
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! A clean raw-bus transaction. Both address preparation and response
recoding are independent of the two tables. The response representation
of the source lookup can be any injection, including a nonlinear one. -/

variable {I K D R A : Type} [Fintype I] [Fintype K] {b n : ℕ}
    (e : I → K) (ie : Function.Injective e)
    (view : I ≃ QROM.Basis D R b) (r : A ↪ Bits b) (raw : A ↪ Bits n)
    (f : I × Bits n → K) (jf : Function.Injective f)

def changeWord (x : I) (y : Bits b) : I :=
  view.symm ((view x).1,QROM.wordXor (view x).2.1 y,(view x).2.2)

@[simp] theorem changeWord_addr (x : I) (y : Bits b) :
    (view (changeWord view x y)).1 = (view x).1 := by simp [changeWord]

theorem changeWord_twice (x : I) (y : Bits b) :
    changeWord view (changeWord view x y) y = x := by
  simp [changeWord,QROM.wordXor_cancel]

def recode (y : Bits n) : Bits b :=
  Function.extend raw r (fun _ _ => false) y

def passReply : Unitary (I × Bits n) :=
  let g := fun z : I × Bits n => (changeWord view z.1 (recode r raw z.2),z.2)
  have t : Function.Involutive g := fun _ => Prod.ext (changeWord_twice ..) rfl
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk g g t t)

def stage (x : I) := f (x,fun _ => false)

theorem stage_inj (hf : Function.Injective f) : Function.Injective (stage f) :=
  fun _ _ he => congrArg Prod.fst (hf he)

def transaction (secret : Bool) : List (Item K) :=
  [.fixed (between e (stage f) ie (stage_inj f jf)), .ask secret,
   .fixed (Join.extend f jf (passReply view r raw)), .ask secret,
   .fixed (between (stage f) e (stage_inj f jf) ie)]

theorem transaction_ok (secret : Bool) (q : Bool → Unitary K) (a : D → A) (U : Unitary I)
    (read : ∀ (t : State K) x y, q secret t (f (x,y)) =
      t (f (x,QROM.wordXor y (raw (a (view x).1)))))
    (row : ∀ (s : State I) x, U s x = s (changeWord view x (r (a (view x).1)))) :
    Along e U (Item.eval q (transaction e ie view r raw f jf secret)) := by
  intro s t eq x
  let u := between e (stage f) ie (stage_inj f jf) t
  let v := q secret u
  let m := Join.extend f jf (passReply view r raw) v
  let out := q secret m
  have right : ∀ i, between (stage f) e (stage_inj f jf) ie out (e i) = out (stage f i) :=
    between_along (stage f) e (stage_inj f jf) ie (WithLp.toLp 2 fun i => out (stage f i))
      out (fun _ => rfl)
  have middle (i : I) (y : Bits n) : m (f (i,y)) =
      v (f (changeWord view i (recode r raw y),y)) :=
    extend_along f jf (passReply view r raw) (WithLp.toLp 2 fun z => v (f z))
      v (fun _ => rfl) (i,y)
  change between (stage f) e (stage_inj f jf) ie out (e x) = _
  rw [right,stage,show out = q secret m from rfl,read,middle]
  have hz (y : Bits n) : QROM.wordXor (fun _ => false) y = y := by
    funext i; simp [QROM.wordXor]
  rw [hz, recode, raw.injective.extend_apply, show v = q secret u from rfl,read,
    changeWord_addr,row]
  have cancel (y : Bits n) : QROM.wordXor y y = (fun _ => false) := by
    funext i; simp [QROM.wordXor]
  rw [cancel]
  exact between_along e (stage f) ie (stage_inj f jf) s t eq _


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join

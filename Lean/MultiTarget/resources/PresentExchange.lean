import PresentFrame
import PresentBits
import PresentGates
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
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

variable {p : Profile} {n m : ℕ} {a : Fin m → Fin (n+1)} {t : Fin (m+1) → Fin (n+1)}
    {f : Fin (n+1)} (ok : Good a t f) (ia : Function.Injective a)
    (h : Tape p) (T : Table p) (x : AddressWire.Space p (n+1))
    (clean : ∀ r, x.2.2 (t r) = false)

local notation "F₀" => frame a f x
local notation "V" => fun ops => Assembly.gate h T (AddressWire.run ops)

include ok ia clean in
private theorem test_step (s : Bits m × Bool) :
    Moves (V (zeroCode p a t f)) (F₀ s) (F₀ (tick s)) := by
  refine zero_moves ok h T _ _ ?_ rfl rfl ?_ ?_
  · intro r
    rw [frame_far _ _ _ _ _ (ok.far r).symm (fun k => ok.above k r),clean]
  · intro r rf
    simp only [frame,ite_eq_right rf,tick]
  · simp only [frame_flag,frame_bit a f x ia ok.off,tick]

include ok ia in
private theorem shift_step (c : Bool) (d : Bits m) (s : Bits m × Bool) :
    Moves (V (mask p c a f d)) (F₀ s) (F₀ (shift c d s)) := by
  refine mask_moves ia ok.off c d h T _ _ rfl rfl ?_ ?_
  · intro r ra
    by_cases e : r = f
    · subst r; rw [frame_flag,frame_flag]; rfl
    rw [frame_far _ _ _ _ _ e ra,frame_far _ _ _ _ _ e ra]
  · intro k
    rw [frame_bit _ _ _ ia ok.off,frame_bit _ _ _ ia ok.off,frame_flag]
    rfl

include ok ia clean in
theorem flank_moves (d : Bits m) (s : Bits m × Bool) :
    Moves (V (flank p a t f d)) (F₀ s) (F₀ (side d s)) := by
  dsimp only [flank]
  rw [AddressWire.run_append,AddressWire.run_append]
  exact ((test_step ok ia h T x clean s).next (shift_step ok ia h T x false d (tick s))).next
    (test_step ok ia h T x clean _)

include ok ia clean in
/-- Every address is allowed, with no assumption that the two endpoints differ.
    All clean temporaries and the flag are restored in the same invocation. -/
theorem exchange_moves (d : Bits m) (y : AddressWire.Space p (n+1))
    (flag : x.2.2 f = false)
    (bus : y.1 = x.1) (header : y.2.1 = x.2.1)
    (swapped : (fun k => y.2.2 (a k)) =
      Equiv.swap (blank m) d (fun k => x.2.2 (a k)))
    (far : ∀ r, (∀ k, r ≠ a k) → y.2.2 r = x.2.2 r) :
    Moves (V (exchange p a t f d)) x y := by
  let w := fun k => x.2.2 (a k)
  have start : F₀ (w,false) = x :=
    frame_eq _ _ _ ia ok.off _ _ rfl rfl (fun _ => rfl) flag (fun _ _ => rfl)
  have finish : F₀ (Equiv.swap (blank m) d w,false) = y :=
    frame_eq _ _ _ ia ok.off _ _ bus header (congrFun swapped)
      ((far f ok.off).trans flag) far
  have run := ((flank_moves ok ia h T x clean d (w,false)).next
    (shift_step ok ia h T x true d _)).next (flank_moves ok ia h T x clean d _)
  rw [side_swap,start,finish] at run
  dsimp only [exchange]
  rw [AddressWire.run_append,AddressWire.run_append]
  exact run


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present

import ReaderLeafAddress
import DispatchAdaptiveCount

/-! Address readers for the board wiring operations. The spare cells
come from the clean suffix, including the two blocks extracted by take. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 8500
variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {S I : ℕ → Type} {m r t l : ℕ} {M N : ℕ → ℕ}
    {a : ∀ n, S n → I n → Bits m} {b : ∀ n, S n → I n → Bits (M n)}
    {c : ∀ n, S n → I n → Bits r} {e : ∀ n, S n → I n → Bits (N n)}

abbrev RoutedAddress {X : ℕ → Type} (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (w : ∀ n, Wiring (a n) (b n)) := Streaming.Address input d (fun n => (w n).idx)

structure RoutedSpare {X : ℕ → Type} (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (w : ∀ n, Spare l (a n) (b n)) where
  live : RoutedAddress input d (fun n => (w n).toWiring)
  free : Streaming.Address input d (fun n => (w n).free)

def sameAddress (v : ∀ n, S n → I n → Bits m) :
    RoutedAddress input d (fun n => Wiring.same (v n)) :=
  Streaming.Address.fixed Fin.val (by intros;rfl)

def joinedAddress {w : ∀ n, Wiring (a n) (b n)} {v : ∀ n, Wiring (c n) (e n)}
    (x : RoutedAddress input d w) (y : RoutedAddress input d v)
    (off : Counter input d (fun n _ _ => M n)) :
    RoutedAddress input d (fun n => (w n).join (v n)) :=
  x.split y _ off (by
    intro n i
    change _ = (pairIndex (w n).idx (v n).idx (Fin.castAdd r i)).val
    rw [pair_low]
    rfl) (by
    intro n i
    change _ = (pairIndex (w n).idx (v n).idx (Fin.natAdd m i)).val
    rw [pair_high]
    rfl)

namespace RoutedSpare

def start (m r t : ℕ) (h : ∀ n, m+r+t ≤ M n) :
    RoutedSpare input d (fun n => scratch (S:=S n) (I:=I n) m r t (M n) (h n)) :=
  ⟨Streaming.Address.fixed Fin.val (by intros;rfl),Streaming.Address.fixed (fun i => m+i.val) (by intros;rfl)⟩

def prepend {w : ∀ n, Spare l (a n) (b n)} (x : RoutedSpare input d w)
    {v : ∀ n, Wiring (c n) (e n)} (y : RoutedAddress input d v)
    (off : Counter input d (fun n _ _ => N n)) :
    RoutedSpare input d (fun n => (w n).prepend (v n)) :=
  ⟨joinedAddress y x.live off,x.free.add off id (by intros;rfl)⟩

def append {w : ∀ n, Spare l (a n) (b n)} (x : RoutedSpare input d w)
    {v : ∀ n, Wiring (c n) (e n)} (y : RoutedAddress input d v)
    (off : Counter input d (fun n _ _ => M n)) :
    RoutedSpare input d (fun n => (w n).append (v n)) :=
  ⟨joinedAddress x.live y off,x.free.route id (by intros;rfl)⟩

def take (r t : ℕ) {w : ∀ n, Spare (r+t) (a n) (b n)} (x : RoutedSpare input d w) :
    RoutedSpare input d (fun n => (w n).take (r:=r) (t:=t)) := by
  refine ⟨⟨?_⟩,x.free.route (Fin.natAdd r) (by intros;rfl)⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact (x.live.get j).congr (by
      intro n _ _ _
      simp only [Spare.take,glue_low])
  · intro j
    exact (x.free.get (Fin.castAdd t j)).congr (by
      intro n _ _ _
      simp only [Spare.take,glue_high]
      rfl)

end RoutedSpare
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed

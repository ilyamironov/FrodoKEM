import StructParts
import StructScore

/-! The structural compiler's plan can be checked directly against a
script with one indexed cell per probe. No choice of physical register
shape or representation of the instruction bodies enters this lemma. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Expansion QuantumPuncture Rewind RewindAmplify
open PrivateCoins Assembly
open Frodo.KEM (Profile)
open scoped Classical
open private Routed.paired from StructParts
noncomputable section

variable {p : Profile} {I J M H Y K : Type} [Fintype I] [Fintype Y] [Fintype K]
    [Nonempty I] [Nonempty Y] {msg : H → J → M} {n q k d B : ℕ}
    {wt : Control.Space I Y n → ℕ}

theorem plan_parts (m : J → M) (t : Control.Tree I J M Y H msg)
    (fit : t.Fits n q k) (clock : Control.Structural.Within t d)
    (ψ : State I) (unit : ‖ψ‖ = 1) (z : Y)
    (e : Layout wt B K) (h : Tape p) (T : Table p)
    (s : Assembly.Script p K) (cells : Fin q → Assembly.Cell p K)
    (hs : s.cells = List.ofFn cells)
    (boot : prepared (gate h T s.boot) s.initial =
      e.pack (Control.Structural.play z t n .boot d (Control.blank z ψ n)))
    (pre : ∀ i : Fin q, BasisGate e (Control.Structural.play z t n (.pre i.val) d)
      (gate h T (cells i).before))
    (post : ∀ i : Fin q, BasisGate e (Control.Structural.play z t n (.post i.val) d)
      (gate h T (cells i).oracle))
    (probes : ∀ i : Fin q, BasisTest e (Control.Structural.event m t n (some i.val))
      (gate h T (cells i).test) (cells i).ready)
    (done : BasisTest e (Control.Structural.event m t n none) (gate h T s.decide) s.event) :
    BasisParts e h T m (Control.compile t fit ψ unit z).plan s := by
  let sc := Control.build z t n q k fit
  constructor
  · rw [Control.Structural.initialized t fit clock]
    exact boot
  · rw [hs]
    change List.Forall₂ _ (List.ofFn (fun i => (sc.body i).probe)) (List.ofFn cells)
    apply Routed.paired
    intro i
    have eq := (Control.Structural.passes z t fit clock).2 i
    have marked : ((sc.body i).probe.layer m).marked =
        Control.Structural.event m t n (some i.val) := by
      ext x
      simp only [Probe.layer, Control.Structural.event, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Control.Structural.readouts m z t fit x).2 i
    refine ⟨?_, ?_, ?_⟩
    · exact eq.1 ▸ pre i
    · exact eq.2 ▸ post i
    · rw [marked]
      exact probes i
  · have eq : sc.event = Control.Structural.event m t n none := by
      ext x
      simp only [Control.Structural.event, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Control.Structural.readouts m z t fit x).1
    change BasisTest e sc.event _ _
    rw [eq]
    exact done

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth

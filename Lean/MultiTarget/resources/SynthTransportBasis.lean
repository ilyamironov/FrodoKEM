import SynthTransportScript
import MatEmbed

/-! Extend a basis implementation along a script simulation. The injection
transports the live layout, so tests need agree only on its image. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthTransport
open Frodo Figure5Expansion QuantumPuncture Rewind RewindAmplify Assembly PrivateCoins
open MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
    {w : I → ℕ} {B : ℕ} {layout : Layout w B K}
    {J M : Type} {m : J → M} {h : Tape p} {T : Table p} {e : K → R}

theorem CellAlong.basis {x : Probe I J M} {a : Cell p K} {b : Cell p R}
    (ok : CellAlong h T e a b) (inj : Function.Injective e)
    (src : BasisMatches layout h T m x a) :
    BasisMatches (Extend.lift inj layout) h T m x b :=
  ⟨Extend.gate inj layout ok.before src.1, Extend.gate inj layout ok.oracle src.2.1,
    Extend.test inj layout ok.test _ _ _ ok.ready src.2.2⟩

theorem probes {xs : List (Probe I J M)} {as : List (Cell p K)} {bs : List (Cell p R)}
    (ok : List.Forall₂ (CellAlong h T e) as bs) (inj : Function.Injective e)
    (src : List.Forall₂ (BasisMatches layout h T m) xs as) :
    List.Forall₂ (BasisMatches (Extend.lift inj layout) h T m) xs bs := by
  induction ok generalizing xs with
  | nil => cases src; exact .nil
  | cons cell _ ih =>
    cases src with
    | cons head tail => exact .cons (cell.basis inj head) (ih tail)

theorem Rel.basis {s : Script p K} {t : Script p R} {P : Public.Plan I J M}
    (ok : Rel h T e s t) (inj : Function.Injective e) (parts : BasisParts layout h T m P s) :
    BasisParts (Extend.lift inj layout) h T m P t := by
  refine ⟨?_, probes ok.cells inj parts.probes,
    Extend.test inj layout ok.decide _ _ _ ok.event parts.decision⟩
  rw [ok.initial]
  exact Extend.start inj layout ok.boot _ _ parts.start

end
end Frodo.Security.SeedOnly.UniformGate.SynthTransport

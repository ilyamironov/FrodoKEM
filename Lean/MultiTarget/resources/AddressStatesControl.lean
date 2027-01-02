import AddressStatesSupport
import SlimAlphabet
import BitLegacy
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open Simulation UniformCircuit
open AddressSupport (names literals support)
open Free.Lower (code Ready)

open MatrixOracle.BitContract (privateCount private_count)

/-- The blank address and the two header addresses of each token in
the transition table are the entire set available to the printer. -/
def literalAddress (m : Machine (Token p)) :
    Option (m.Letter × Bool) → Figure5QuantumCPA.Addr p
  | none => (blank p).2
  | some (x,false) => x.val.2.1.2.1
  | some (x,true) => x.val.2.2.2.1

theorem printer_floor (m : Machine (Token p)) (h : Function.Surjective (literalAddress m)) :
    privateCount p ≤ 18*m.states+1 := by
  rw [← private_count]
  refine (Fintype.card_le_of_surjective _ h).trans ?_
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  have := m.card_letter
  omega

variable {I : Type} [Fintype I] (backend : Free.Lower.Backend p I w)
    (script : Assembly.Script p I) (clean : ∀ i, addr (backend.embed i).1 = blank p)
    (ok : Ready backend.embed backend.gates script.decide) (calls : 0 < script.decide.calls)
    (m : Machine (Token p)) {n t : ℕ} {input : List Bool}
    (printed : m.emits n input t (Assembler.emit (backend.listing script)))

include clean ok calls printed in
theorem printer_surjective : Function.Surjective (literalAddress m) := by
  intro a
  rcases support_ready backend.embed backend.embed.injective clean script.initial
    backend.gates script.decide ok calls a with h|h
  · exact ⟨none,h.symm⟩
  obtain ⟨x,hx,leftOrRight⟩ := terminal_token (backend.listing script) a h
  obtain ⟨ys,_,hm⟩ := m.slim_emits printed
  rw [← hm] at hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  rcases leftOrRight with l|r
  · exact ⟨some (y,false),l.symm⟩
  · exact ⟨some (y,true),r.symm⟩

include clean ok calls printed in
theorem terminal_states : privateCount p ≤ 18*m.states+1 :=
  printer_floor m (printer_surjective backend script clean ok calls m printed)


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit

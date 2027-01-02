import AddressLimitLookup
import AddressLimitNames
import PublicLowerScript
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


/-! Lift the address requirement for one leaf to the whole terminal
block. Neither sequencing nor taking an adjoint can erase a literal. -/
private theorem dagger_names (g : Op p w) : names g.dagger = names g := by
  cases g with
  | localGate g => cases g <;> rfl
  | _ => rfl

theorem support_inverse {gs : List (Op p w)} {a : Figure5QuantumCPA.Addr p}
    (h : a ∈ support gs) : a ∈ support (daggerBlock gs) := by
  obtain ⟨g,hg,ha⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨g.dagger,List.mem_map.mpr ⟨g,List.mem_reverse.mpr hg,rfl⟩,
    (dagger_names g).symm ▸ ha⟩

variable {I : Type} [Fintype I] (e : I → Register p (w+1)) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (i₀ : I)
    (f : Program p I → List (Op p (w+1)))

include inj clean i₀ in
theorem support_ready (v : Program p I) (ok : Ready e f v) (calls : 0 < v.calls)
    (a : Figure5QuantumCPA.Addr p) :
    a = (blank p).2 ∨ a ∈ support (code f v) := by
  by_cases h : a = (blank p).2
  · exact .inl h
  right
  induction v with
  | block b => simp [Program.calls] at calls
  | lookup view enc =>
    exact (touched_subset _ a
      (private_all e inj clean i₀ (f (.lookup view enc)) view enc ok (Finset.mem_univ a))).resolve_left h
  | seq l r il ir =>
    rw [Free.Lower.code_seq,support,List.flatMap_append,List.mem_append]
    change Ready e f l ∧ Ready e f r at ok
    rw [Program.calls] at calls
    by_cases hle : 0 < l.calls
    · exact .inl (il ok.1 hle)
    · exact .inr (ir ok.2 (by omega))
  | inverse l ih =>
    exact support_inverse (ih ok calls)

theorem name_token (g : Op p (w+1)) (a : Figure5QuantumCPA.Addr p) (ha : a ∈ names g) :
    ∃ x ∈ Assembler.instruction g, a = x.2.1.2.1 ∨ a = x.2.2.2.1 := by
  cases g with
  | localGate g =>
    cases g with
    | read x i =>
      refine ⟨(.read,x,(initial p 0).1),by simp [Assembler.instruction,Assembler.issue],?_⟩
      exact .inl (by simpa [names,literals] using ha)
    | swap x y i =>
      refine ⟨(.swap,x,y),by simp [Assembler.instruction,Assembler.issue],?_⟩
      simpa [names,literals] using ha
    | _ => simp [names,literals] at ha
  | _ => simp [names] at ha

theorem terminal_token (l : Assembler.Listing p w) (a : Figure5QuantumCPA.Addr p)
    (h : a ∈ support l.tail) :
    ∃ x ∈ Assembler.emit l, a = x.2.1.2.1 ∨ a = x.2.2.2.1 := by
  obtain ⟨g,hg,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,eq⟩ := name_token g a ha
  exact ⟨x,List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨g,hg,hx⟩)),eq⟩


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit

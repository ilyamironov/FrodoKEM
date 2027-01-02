import RoutePlace

/-! The feed operation computes one enable bit for the whole seed,
    applies a controlled XOR at every destination and uncomputes both
    work bits. The public address tag is stored with inverted polarity. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def bundle (p : Profile) {n m : ℕ} (tag present valid t₁ t₂ : Fin (n+1))
    (src dst : Fin m → Fin (n+1)) : List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.x tag)), .legacy (.localGate (.ccx present valid t₁)),
    .legacy (.localGate (.ccx tag t₁ t₂))] ++
  (List.finRange m).map (fun k => .legacy (.localGate (.ccx t₂ (src k) (dst k)))) ++
  [.legacy (.localGate (.ccx tag t₁ t₂)), .legacy (.localGate (.ccx present valid t₁)),
    .legacy (.localGate (.x tag))]

structure Good {n m : ℕ} (tag present valid t₁ t₂ : Fin (n+1))
    (src dst : Fin m → Fin (n+1)) : Prop where
  work : t₁ < t₂
  before : t₂ < tag
  low : tag < present
  flags : present < valid
  above : ∀ k, tag < dst k
  below : ∀ k, dst k < present
  data : ∀ k, valid < src k
  inj : Function.Injective dst

variable (p : Profile) {n m : ℕ} {tag present valid t₁ t₂ : Fin (n+1)}
    {src dst : Fin m → Fin (n+1)} (ok : Good tag present valid t₁ t₂ src dst)

include ok

theorem bundle_elementary : ∀ g ∈ bundle p tag present valid t₁ t₂ src dst,
    MarkGate.Elementary g := by
  have a := ok.work
  have b := ok.before
  have c := ok.low
  have d := ok.flags
  intro g h
  simp only [bundle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
  rcases h with ((rfl|rfl|rfl)|⟨k,_,rfl⟩)|(rfl|rfl|rfl)
  all_goals try trivial
  all_goals simp only [MarkGate.Elementary]
  all_goals try (have := ok.above k; have := ok.below k; have := ok.data k)
  all_goals omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed

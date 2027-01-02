import AddressLimitReach

/-! Address reachability for arbitrary complex amplitudes. -/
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

def Supports (s : Finset (Pair p)) (ψ : State (Register p w)) :=
  ∀ x, addr x.1 ∉ s → ψ x = 0

variable {s : Finset (Pair p)} {ψ : State (Register p w)}

theorem Supports.toggle (hs : Supports s ψ) (i : Fin w)
    (f : Register p w → Bool) (hf : ∀ a b, f (a, Local.flip i b) = f (a,b)) :
    Supports s (Local.toggleGate i f hf ψ) := by
  intro x hx
  change ψ (Local.toggle i f x) = 0
  apply hs
  unfold Local.toggle
  split <;> exact hx

theorem Supports.onWire (hs : Supports s ψ) (i : Fin w) (U : Unitary Bool) :
    Supports s (Local.onWire i U ψ) := by
  intro x hx
  have eq : Structural.Control.slice i x ψ = 0 := by
    ext b
    exact hs (x.1,Function.update x.2 i b) hx
  rw [← Structural.Control.at_wire i x,Structural.Control.sliced,eq,map_zero]
  rfl

theorem Supports.swap (hs : Supports s ψ) (u v : Header p) (i : Fin w) :
    Supports (cross s u v) (Local.swapGate u v i ψ) := by
  intro x hx
  change ψ (Local.swapHeader u v i x) = 0
  apply hs
  let : DecidableEq (Header p) := Classical.typeDecidableEq _
  unfold Local.swapHeader
  split
  · intro h
    apply hx
    simpa using cross_mem s u v (Equiv.swap u v x.1) h
  · exact fun h => hx (cross_subset _ _ _ h)

theorem Supports.localGate (hs : Supports s ψ) (g : Local (Header p) w) :
    Supports (step s (.localGate g)) (g.run ψ) := by
  cases g with
  | x i => exact hs.toggle i (fun _ => true) (fun _ _ => rfl)
  | cx a i =>
    rw [Local.run]
    split
    · exact hs.toggle i _ _
    · exact hs
  | ccx a b i =>
    rw [Local.run]
    split
    · exact hs.toggle i _ _
    · exact hs
  | had i => exact hs.onWire i _
  | t i => exact hs.onWire i _
  | tdg i => exact hs.onWire i _
  | read r i =>
    rw [Local.run]
    exact hs.toggle i _ _
  | swap u v i => exact hs.swap u v i

theorem Supports.drive (hs : Supports s ψ) (src : Option (ReplyPin p)) (dst : ReplyPin p)
    (i : Fin w) : Supports s (ReplyPin.atPort src dst i ψ) := by
  intro x hx
  change ψ (ReplyPin.drive src dst x.1 (x.2 i),x.2) = 0
  apply hs
  unfold ReplyPin.drive
  split
  · cases dst <;> exact hx
  · exact hx

theorem Supports.op (hs : Supports s ψ) (h : Tape p) (T : Table p) (g : Op p w) :
    Supports (step s g) (Assembly.gate h T g.lower ψ) := by
  cases g with
  | localGate g => exact hs.localGate g
  | tap j i => exact hs.toggle i (fun x => ReplyPin.get x.1 j) (fun _ _ => rfl)
  | drive a b i => exact hs.drive a b i
  | shared =>
    rintro ⟨⟨⟨a,b⟩,r⟩,u⟩ hx
    change ((expand p w).run T) ψ (((a,b),r),u) = 0
    rw [expand_apply]
    exact hs _ hx
  | privateHash =>
    rintro ⟨⟨r,a,y⟩,u⟩ hx
    rw [AddressSupport.hash]
    exact hs _ hx

theorem Supports.block (hs : Supports s ψ) (h : Tape p) (T : Table p) (gs : List (Op p w)) :
    Supports (reach s gs) (Assembly.gate h T (UniformGate.block gs) ψ) := by
  induction gs generalizing s ψ with
  | nil => exact hs
  | cons g gs ih => exact ih (hs.op h T g)


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit

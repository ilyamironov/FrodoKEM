import BitSparseStage

/-! The source-facing interface to individual adaptive environment tests.
The public packet is the one used by the existing monitor. No enumeration
of the load-key or match-key type is needed by these circuits. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage.Direct
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle Source.Adaptive.Readout
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ} [NeZero u] (z : Packet p u c)
  (h : Tape p) (T : Table p) (w : ℕ) (b : Field p)

theorem load_source (a : Address p u c × Source.Adaptive.Readout.Data p) (target : Bool) :
    let out := env (context z h T) z.1.candidate b b (Classical.arbitrary _) (fun _ => false)
      (w:=w) (.inl a)
    ∀ ψ, gate h T (parse 3 (tokens (loadAt z a))).boot ψ
      (state p false false (toggle out target)) = ψ (state p false false target) := by
  dsimp only
  rw [← loadAt_eval]
  exact parsed h T _ target

theorem match_source (a : Source.Adaptive.Readout.Slot u c × (Derive p ⊕ Final p))
    (target : Bool) :
    let out := env (context z h T) z.1.candidate b b (Classical.arbitrary _) (fun _ => false)
      (w:=w) (.inr (.inl a))
    ∀ ψ, gate h T (parse 3 (tokens (.check (matchAt z a)))).boot ψ
      (state p false false (toggle out target)) = ψ (state p false false target) := by
  dsimp only
  rw [← matchAt_eval]
  exact parsed h T (.check (matchAt z a)) target

/-- The same clean block can follow the projected loader, preserving the
selected oracle bits. Its width is the projection length plus four work
bits and the common ports. -/
theorem projected_load {n : ℕ} (pick : Fin n → Fetch.Location p)
    (a : Address p u c × Source.Adaptive.Readout.Data p) :
    let out := env (context z h T) z.1.candidate b b (Classical.arbitrary _) (fun _ => false)
      (w:=w) (.inl a)
    Fetch.Pull h T (BitSparse.Project.test pick (loadAt z a)) (initial p (n+3+1))
      (Fetch.view p n 3 (Fetch.bit h T ∘ pick,state p false false out)) := by
  dsimp only
  rw [← loadAt_eval]
  exact BitSparse.Project.tested pick h T _

end
end Frodo.Security.SeedOnly.UniformGate.Stage.Direct

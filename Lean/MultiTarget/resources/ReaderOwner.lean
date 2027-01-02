import ReaderFirst
import ReaderPublic
import MatAdaptive

/-! The owner rule applies to the packet actually seen by the machine.
It does not require distinct digests, keys, or registered matrices. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 7500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {d : ℕ} {U C : ℕ → ℕ} [∀ n, NeZero (U n)] (sz : Sizes U C)
  (g : G₁ p) (digest : Field p)

def ownerAt : Counter (packetInput p U C true) d (fun n x _ =>
    (Wire.digestOwner p (g ∘ x.1.keys) digest).val) :=
  (firstAt sz.users (fun _ x j => decide (g (x.1.keys j) = digest))
    ((keyAt (Counter.reg ⟨1,by omega⟩) sz).map (fun k => decide (g k = digest)))).congr (by
      intro n x r _
      simp only [firstHit,Wire.digestOwner,Function.comp_apply,decide_eq_true_eq])

def encryptionAt (T : Table p) : Read (packetInput p U C true) d
    (fun n x _ => MatrixOracle.reencrypt x.2 x.1.keys g T digest) :=
  let who := ownerAt (d:=d) sz g digest
  (((matrixAt who sz).pair (keyAt who sz)).map (fun z =>
    MatrixOracle.encrypt z.1 T z.2)).congr (by
      intro n x r _
      simp only [index0_val,MatrixOracle.reencrypt])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus

import PublicPhysical
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact

private theorem blank_last (p : Profile) (n l : ℕ) :
    (Wide.Common.view p n l (Wide.Common.blank p n l)).2.2 (Fin.last _) = false :=
  Physical.Suffix.high ((Fetch.view p (portWidth p+n) (portWidth p+2)).symm (initial p _)).1
    (fun _ => false) (Fin.last l)

theorem start_clear : (run a sz j z).initial ∉ (run a sz j z).event := by
  rw [run_eq]
  simp only [executable,indexed,Indexed.mark,Coherent.Synth.mark,Coherent.marks,
    Coherent.flagged,Finset.mem_filter,Finset.mem_univ,true_and]
  change (Wide.Common.view p (WideRead.span p W Q S) ℓ
    (Wide.Common.blank p (WideRead.span p W Q S) ℓ)).2.2 (Fin.last _) ≠ true
  rw [blank_last]
  decide

theorem common_signal : ∀ c ∈ (run a sz j z).cells, c.ready = (run a sz j z).event := by
  rw [run_eq]
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  rfl

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free

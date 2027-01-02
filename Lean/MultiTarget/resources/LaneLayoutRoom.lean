import BitContract
import LanePins
import LaneClip
import LowRoom

/-! The selector can host the fixed control panel. The existing sparse
    reserve hosts all split and merge scratch, including the two extra rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false

theorem panel_room (p : Profile) (w u c q : ℕ) [NeZero u] [NeZero c] :
    Panel.width p < Packed.Tick.Sweep.wires p w u c q (2*q) := by
  have width : Panel.width p < 1000000000 := by
    unfold Panel.width BitSparse.Packed.localSize Panel.size Panel.raw portWidth
    rw [BitContract.row_length]
    obtain ⟨l,v,g⟩ := p
    cases l <;> cases v <;> cases g <;> decide
  have bound := room_large p w u c q
  omega

private theorem mono (p : Profile) (x y : ℕ) (h : x ≤ y) :
    Fintype.card (Extra p x) ≤ Fintype.card (Extra p y) := by
  have idx := Nat.add_le_add_right h 2
  have bound : 3*routeBudget (x+2) (addressWidth p) (Source.Translate.spill p)+2 ≤
    3*routeBudget (y+2) (addressWidth p) (Source.Translate.spill p)+2 := by
    unfold routeBudget
    gcongr
  let f : Extra p x → Extra p y
    | .inl i => .inl i
    | .inr (.inl (.inl i)) => .inr (.inl (.inl i))
    | .inr (.inl (.inr (i,j))) => .inr (.inl (.inr (Fin.castLE idx i,j)))
    | .inr (.inr i) => .inr (.inr (Fin.castLE bound i))
  apply Fintype.card_le_of_injective f
  rintro (a|((b|⟨i,j⟩)|k)) (a'|((b'|⟨i',j'⟩)|k')) eq <;> simp [f,Fin.ext_iff] at eq ⊢ <;> exact eq

theorem aux_room (p : Profile) (w q : ℕ) :
    Fintype.card (Extra p (count p q)) ≤ BitSparse.Packed.reserveSize p w q (SynthField.need p w) := by
  apply (mono p _ _ (count_le p q)).trans
  unfold BitSparse.Packed.reserveSize BitSparse.Packed.scratch BitSparse.Packed.need
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane

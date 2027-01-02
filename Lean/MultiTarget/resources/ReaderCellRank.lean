import DirectEventBits

/-! Public arithmetic of the actual one-hot state bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Source Source.Adaptive.Readout
open Frodo.KEM (Profile)
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w k : ℕ}

@[simp] theorem rank_port (j : PortBit p w u c) :
    Rank.position (Cell.port (k:=k) j) = Rank.position j := rfl

@[simp] theorem rank_halted (x : Cut p w) :
    Rank.position (Cell.halted (u:=u) (c:=c) (k:=k) x) =
      Fintype.card (PortBit p w u c) + Rank.position x := rfl

@[simp] theorem rank_cursor (x : Cursors p w u) :
    Rank.position (Cell.cursor (c:=c) (k:=k) x) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) + Rank.position x) := rfl

@[simp] theorem rank_tag (i : Fin (2*k+2)) (v : Option (Source.Adaptive.Readout.Tag p)) :
    Rank.position (Cell.tag (w:=w) (u:=u) (c:=c) i v) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Cursors p w u) + (Rank.position v +
        Fintype.card (Option (Source.Adaptive.Readout.Tag p)) * i.val))) := rfl

private theorem tag_count (p : Profile) (k : ℕ) :
    Fintype.card (Σ _ : Fin (2*k+2), Option (Source.Adaptive.Readout.Tag p)) =
      (2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) := by
  simp only [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]

@[simp] theorem rank_before (i : Fin (k+1)) :
    Rank.position (Cell.before (p:=p) (w:=w) (u:=u) (c:=c) i) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Cursors p w u) + ((2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) + i.val))) := by
  rw [← tag_count]
  rfl

@[simp] theorem rank_last :
    Rank.position (Cell.last : Cell p w u c k) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Cursors p w u) + ((2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) +
        (k+1 + 0)))) := by
  rw [← tag_count,← Fintype.card_fin (k+1)]
  rfl

@[simp] theorem rank_number (i : Fin u) (j : Option (Fin c)) :
    Rank.position (Cell.number (p:=p) (w:=w) (k:=k) i j) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Cursors p w u) + ((2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) +
        (k+1 + (1 + (Rank.position j + (c+1)*i.val)))))) := by
  rw [← tag_count,← Fintype.card_fin (k+1),
    show c+1 = Fintype.card (Option (Fin c)) by rw [Fintype.card_option,Fintype.card_fin]]
  rfl

@[simp] theorem rank_refusal (i : Fin u) (ct : Cipher p) :
    Rank.position (Cell.refusal (w:=w) (c:=c) (k:=k) i ct) =
      Fintype.card (PortBit p w u c) + (Fintype.card (Cut p w) +
      (Fintype.card (Cursors p w u) + ((2*k+2)*Fintype.card (Option (Source.Adaptive.Readout.Tag p)) +
        (k+1 + (1 + (u*(c+1) + (Rank.position ct + Fintype.card (Cipher p)*i.val))))))) := by
  have count : Fintype.card (Σ _ : Fin u, Option (Fin c)) = u*(c+1) := by
    simp only [Fintype.card_sigma,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_option,Fintype.card_fin]
  rw [← tag_count,← count,← Fintype.card_fin (k+1)]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard

import PhysGen
import PhysSetup

/-! # Explicit oracle rows for the public-setup fixture

The final table returns its prekey argument. Position one of the
decapsulation reply is the first data bit after the validity flag. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.Example
open Frodo Figure5Profile
open Frodo.KEM (Profile)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

def salt (p : Profile) : Salt p := Vector.replicate _ 0
def fb (p : Profile) : Field p := msg p

def coins (p : Profile) : Shared.Coins p 1 1 :=
  (fun _ => Vector.replicate _ 1, fun x => x.2.2, fun _ => msg p, fun _ => msg p)

private theorem pos (p : Profile) : 0 < p.secBytes := by
  unfold Profile.secBytes Profile.b
  cases p.level <;> decide

def j (p : Profile) : Fin (Source.replyWidth p) :=
  ⟨1, by have := pos p; unfold Source.replyWidth; omega⟩

private theorem readout (p : Profile) (x : UInt8) :
    Source.decapBits (p:=p) (some (Vector.replicate _ x)) (j p) = x.toBitVec.getLsbD 0 := by
  change (Figure5Wire.field (Vector.replicate p.secBytes x))[0]?.getD false = _
  have h := pos p
  generalize p.secBytes = n at h ⊢
  cases n with
  | zero => omega
  | succ n =>
    simp [Figure5Wire.field, Ietf.octets, Figure5Wire.bits, Figure5Wire.octetBits,
      List.replicate_succ]

theorem no (p : Profile) :
    Source.decapBits (p:=p) (some ((coins p).2.1 (ct p,salt p,fb p))) (j p) = false :=
  (readout p 0).trans rfl

theorem yes (p : Profile) :
    Source.decapBits (p:=p) (some ((coins p).2.1 (ct p,salt p,(coins p).1 (msg p,msg p,salt p))))
      (j p) = true :=
  (readout p 1).trans rfl

theorem many (p : Profile) : Nontrivial (Seed p) := by
  have h : 0 < p.seedSEBytes := by
    have := pos p
    unfold Profile.seedSEBytes
    cases p.variant <;> simp <;> omega
  refine ⟨seed p,Vector.replicate _ 1,fun e => ?_⟩
  have g := congrArg (fun x : Seed p => x.get ⟨0,h⟩) e
  simp [seed,Vector.get] at g

end
end Frodo.Security.SeedOnly.UniformGate.Physical.Example

import SynthFieldBudget
import CoherentPayload

/-! A single instruction body for every response value and every restore
literal. The endpoint is a read-only prefix of the data register. The
unmodified trailing register uses the ordinary Physical.label layout. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField.Loaded
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout QuantumChallengeCell QuantumSparseStorage.SlotGates
open Physical Coherent
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n a u t c k m q d H : ℕ}

def carry (x : Bits m) (v : Register p (n+a)) : Register p (Operand.prefixSize m n + a) :=
  let y := concat.symm v.2
  (v.1,concat (Operand.inputs x (BitRecord.zero _) y.1,y.2))

theorem carry_place (x : Bits m) (r : Header p) (s : Bits n) (y : Bits (1+m))
    (t : Bits a) (v : Bits u) (k : ℕ) :
    carry x (place r s y t v k) =
      place r (Operand.inputs x (BitRecord.zero _) s) y t v k := by
  simp only [carry,place,Equiv.symm_apply_apply]

def operand (q : Pulse.Payload.Pin p w u H → Bool) : Bits (8*p.secBytes) :=
  fun i => q (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))

theorem operand_eq (r : Field p) (H w u j : ℕ) :
    operand (Pulse.Payload.encode H (some (.restore r,j) : Pulse.Output p w u)) =
      bytes _ r := rfl

abbrev total (p : Profile) (w a q H k : ℕ) :=
  Operand.prefixSize (8*p.secBytes) (Source.Translate.width p w) +
    (Physical.extra p w a q H k+1)

def plan (p : Profile) (w a q H : ℕ) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k) :
    Plan p (total p w a q H k) where
  ops := Operand.circuit p (bytes _ (Classical.arbitrary (Field p))) (Source.Translate.width p w)
    (tableWidth p a q) (H*entryWidth p w) hk
  clear := by
    intro g hg
    obtain ⟨l,hl,_⟩ := operand_primitive p (bytes _ (Classical.arbitrary (Field p)))
      (Source.Translate.width p w) (tableWidth p a q) (H*entryWidth p w) hk g hg
    exact ⟨l,hl⟩

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (cx : Address (Derive p) a) (w q H : ℕ) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (T : Table p) (ψ : State (Register p (total p w a q H k))) (x : Label p w d)
local notation "b₀" => Classical.arbitrary (Field p)
local notation "lab" => Physical.label cx q H k b₀ (emptyEntry p w)

theorem action (h : Tape p) (r s y : Field p) (he : Equiv.swap r s = Equiv.swap b₀ y) :
    gate h T (block (plan p w a q H hk).ops) ψ (carry (bytes _ y) (lab x)) =
      ψ (carry (bytes _ y) (lab ((Coherent.swapped w d r s).pull x))) := by
  let v := Control.visible _ _ d x
  have hv : Control.visible _ _ d ((Coherent.swapped w d r s).pull x) = (Equiv.swap b₀ y v.1,v.2) := by
    unfold Coherent.swapped
    rw [history_visible,←he,swap_value]
  have hr : Physical.records (emptyEntry p w) H ((Coherent.swapped w d r s).pull x) =
      Physical.records (emptyEntry p w) H x := by
    funext i
    simp only [Physical.records,Coherent.swapped,history_fixed]
  rw [form,form,hv,hr,carry_place,carry_place]
  exact Operand.run h T _ b₀ y v.1 _ _ _ hk ψ

theorem restore (h : Tape p) (V : View p u c) (g : G₁ p) (r : Field p) (j : ℕ) :
    let op : Pulse.Output p w u := some (.restore r,j)
    let data := operand (Pulse.Payload.encode H op)
    gate h T (block (plan p w a q H hk).ops) ψ (carry data (lab x)) =
      ψ (carry data (lab ((Coherent.restore V T g b₀ w d r j).pull x))) :=
  action cx w q H hk T ψ x h r b₀ r (Equiv.swap_comm _ _)

theorem response [NeZero u] (z : Packet p u c) (coin : Coins p t)
    (i : Fin u) (ct : Source.Cipher p) (sel : Option (Derive p)) (j : ℕ) :
    let h := PrivateCoins.eval coin
    let V := Stage.context z h T
    let g := (Wire.splitTape p h).1
    let data := Operand.reindex p (Response.result z coin i ct sel)
    gate h T (block (plan p w a q H hk).ops) ψ (carry data (lab x)) =
      ψ (carry data (lab ((Coherent.reply V T g b₀ w d i ct sel j).pull x))) := by
  intro h V g data
  have eq : data = bytes _ (SeedOnly.response V.tables V.pk i ct.1 ct.2 sel) := by
    unfold data
    rw [Response.result_ok z coin i ct sel T,Operand.private_bytes]
  rw [eq]
  exact action cx w q H hk T ψ x h b₀ _ _ rfl

end
end Frodo.Security.SeedOnly.UniformGate.SynthField.Loaded

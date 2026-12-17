import SeedLive

/-! Physical seed swaps can be performed online or pre-sampled at the
start of the game. On every continuation only unused cells of the seed
tape influence future ciphertexts or returned keys. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
set_option warn.classDefReducibility false

variable (T : Tables u D M S C M) (pk : Fin u → D) (salt : (GHS5.Slot u c) → S)
  (m : (GHS5.Slot u c) → M) (r : (GHS5.Slot u c) → R) (keys : (GHS5.Slot u c) → M) (enc : D → M → R → C)


open private QuantumChallengeCell.amp_sq from SecurityProofs.Quantum.ChallengeFramed
open private QuantumDecapInstrument.Sequence.atTable from SecurityProofs.Quantum.DecapCircuit

local notation "J" => GHS5.Slot u c
local notation "A" => Code u c D M S R C M Z
local notation "V" => Ket (D × M × S) R Z
attribute [local instance 2000] Classical.typeDecidableEq

private theorem compute_scale (U : Unitary Z) (v : V) (w : ℂ) :
    compute U (w • v) = w • compute U v := by
  ext ⟨i,db⟩
  exact congrArg (fun a : State Z => a i)
    (U.map_smul w (QuantumDecapInstrument.Sequence.atTable v db))

private theorem part_scale {I B : Type} [Fintype I] (p : I → B) (o : B)
    (v : State I) (w : ℂ) : part p o (w • v) = w • part p o v := by
  ext i
  simp only [part_apply,PiLp.smul_apply]
  split <;> simp

private theorem visible_scale (p : Z → Z) (o : Z) (v : V) (w : ℂ) :
    Measured.visible p (w • v) o = w • Measured.visible p v o :=
  part_scale (I:= Z × DB (D × M × S) R) (fun zi => p zi.1) o v w

private theorem swapped_scale (a : A) (l : History u C S) (v : V) (w : ℂ) :
    swapped T pk salt m r keys enc a l (w • v) = ‖w‖^2 * swapped T pk salt m r keys enc a l v := by
  induction a generalizing l v with
  | done E =>
    simp only [swapped,QROM.acceptMass,PiLp.smul_apply,norm_smul,mul_pow,mul_sum]
  | gate _ _ ih | final _ _ ih => rw [swapped,swapped,compute_scale,ih]
  | pair _ _ ih | challenge _ _ ih => rw [swapped,swapped, LinearIsometryEquiv.map_smul,ih]
  | observe _ _ ih => simp only [swapped, visible_scale, ih, mul_sum]
  | decap i ct s a ih =>
    rw [swapped,swapped]
    split
    · exact ih _ _ _
    · simp only [part_scale, ih,mul_sum]

variable (dummy : GHS5.Slot u c → M) (b : Bool) (z : R)

private theorem swapped_same (a : A)
    {U : Finset J} {g h d : ℕ} (cap : Bounded a U g h d)
    (r' : J → R) (same : ∀ j ∈ U, r j = r' j) (l : History u C S) (v : V) :
    swapped T pk salt m r (keysFor T pk salt m r dummy b enc) enc a l v =
      swapped T pk salt m r' (keysFor T pk salt m r' dummy b enc) enc a l v := by
  induction a generalizing l v U g h d with
  | done => rfl
  | gate _ _ ih => rw [swapped,swapped,ih cap same]
  | pair _ _ ih | final _ _ ih => rw [swapped,swapped,ih cap.2 same]
  | observe p a ih =>
    rw [swapped,swapped]
    exact sum_congr rfl fun i _ => ih i (cap i) same _ _
  | challenge j a ih =>
    have key : keysFor T pk salt m r dummy b enc j = keysFor T pk salt m r' dummy b enc j := by
      rw [keysFor,keysFor,same j cap.1]
    rw [swapped,swapped,key,same j cap.1]
    exact ih _ (cap.2 _) (fun i hi => same i (erased hi).2) _ _
  | decap i ct s a ih =>
    rw [swapped,swapped]
    split
    · exact ih _ (cap.2 _) same _ _
    · exact sum_congr rfl fun x _ => ih _ (cap.2 _) same _ _

theorem presample (a : A) {U : Finset J} {g h d : ℕ} (cap : Bounded a U g h d)
    (l : History u C S) (v : V) :
    (∑ r : J → R, swapped T pk salt m r (keysFor T pk salt m r dummy b enc) enc a l v) /
      Fintype.card (J → R) =
    play T pk enc dummy b z true (fun j => (m j,salt j)) a l v := by
  induction a generalizing l v U g h d with
  | done =>
    have nz : (Fintype.card (J → R) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [swapped,play,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ nz]
    unfold QROM.acceptMass
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  | gate _ _ ih => simp only [swapped,play,ih cap]
  | pair _ _ ih | final _ _ ih => simp only [swapped,play,ih cap.2]
  | observe p a ih =>
    simp only [swapped,play]
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun i _ => ih i (cap i) _ _
  | challenge j a ih =>
    let game := fun r : J → R => swapped T pk salt m r (keysFor T pk salt m r dummy b enc)
      enc (.challenge j a) l v
    rw [refresh j game,play,sum_div]
    apply sum_congr rfl
    intro y _
    let out := answer T pk enc dummy b j (m j,salt j) y
    have eq (r : J → R) : game (Function.update r j y) =
        swapped T pk salt m r (keysFor T pk salt m r dummy b enc) enc (a out)
          ((j.1,out.1,salt j)::l) (frame (pk j.1,m j,salt j) y v) := by
      have key : keysFor T pk salt m (Function.update r j y) dummy b enc j = out.2.2 := by
        rw [keysFor,Function.update_self]
        by_cases tr : b = true <;> simp [out,answer,tr]
      unfold game
      rw [swapped,key,Function.update_self]
      apply swapped_same T pk salt m _ enc dummy b _ (cap.2 out) r
      exact fun i hi => Function.update_of_ne (erased hi).1 _ _
    rw [← ih out (cap.2 out)]
    simp only [eq,step,ite_true,sampleFrame,swapped_scale,QuantumChallengeCell.amp_sq,← mul_sum]
    ring
  | decap i ct s a ih =>
    simp only [swapped,play]
    by_cases hit : Plan.forbidden false pk l i ct s
    · simp only [ite_eq_left hit,ih _ (cap.2 _)]
    · simp only [ite_eq_right hit]
      rw [sum_comm,sum_div]
      exact sum_congr rfl fun x _ => ih _ (cap.2 _) _ _

end
end Frodo.Security.SeedOnly

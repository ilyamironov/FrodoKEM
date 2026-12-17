import SecurityProofs.Quantum.RewindPatch

/-!
Independent challenge tapes for a split FrodoKEM oracle. Apply after the
seed-read change, with slot messages, salts, encryption seeds and ciphertext
bodies fixed. X indexes the prekey table and Y indexes the final hash.
Use x j = (digest j, message j, salt j) and y k j = (body j, salt j, k j).

The `guard` may enforce distinct salt/prekey pairs, sufficient for distinct
final inputs. Scores on the excluded event are set to zero in *both* arms.
`two_swaps` exchanges the prekey cells in both arms. In the authentic arm
it then exchanges final cells at addresses that depend on the new prekeys.
The random arm keeps the entire final table unchanged. The identities hold
for scores that access the whole tables, including before a challenge.
-/

namespace Frodo.Security.QuantumPuncture.Rewind.TwoSwaps
open Finset
open scoped Classical
noncomputable section
variable {J X Y M K S : Type}
section
variable [Fintype J] [Fintype X] [Fintype Y]
  [Fintype M] [Nonempty M] [Fintype K] [Nonempty K]

def uniform {I : Type} [Fintype I] (f : I → ℝ) := (∑ i, f i) / Fintype.card I

private theorem exchange (x : J → X) (inj : Function.Injective x)
    (score : (X → M) → (J → M) → ℝ) :
    uniform (fun g => score g (g ∘ x)) =
      uniform (fun g => uniform (fun k => score (Patch.patch x g k) k)) := by
  unfold uniform
  rw [Patch.presample x inj score, ← sum_div, div_div, mul_comm]

private theorem uniform_const {I : Type} [Fintype I] [Nonempty I] (c : ℝ) :
    uniform (fun _ : I => c) = c := by
  have nz : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,mul_div_cancel_left₀ _ nz]

/-- k is the prekey tape and v is the returned key tape. -/
abbrev Score (J X Y M K : Type) :=
  (X → M) → (Y → K) → (J → M) → (J → K) → ℝ

def original (real : Bool) (x : J → X) (y : (J → M) → J → Y)
    (guard : (J → M) → Prop) (score : Score J X Y M K) : ℝ :=
  uniform fun g : X → M =>
    let k := g ∘ x
    if guard k then
      uniform fun f : Y → K => uniform fun v : J → K =>
        score g f k (if real then f ∘ y k else v)
    else 0

def patched (real : Bool) (x : J → X) (y : (J → M) → J → Y)
    (guard : (J → M) → Prop) (score : Score J X Y M K) : ℝ :=
  uniform fun g : X → M => uniform fun k : J → M =>
    if guard k then
      uniform fun f : Y → K => uniform fun v : J → K =>
        score (Patch.patch x g k) (if real then Patch.patch (y k) f v else f) k v
    else 0

theorem two_swaps (real : Bool) (x : J → X) (y : (J → M) → J → Y)
    (guard : (J → M) → Prop) (inj : Function.Injective x)
    (safe : ∀ k, guard k → Function.Injective (y k)) (score : Score J X Y M K) :
    original real x y guard score = patched real x y guard score := by
  let first := fun (g : X → M) (k : J → M) =>
    if guard k then
      uniform fun f : Y → K => uniform fun v : J → K =>
        score g f k (if real then f ∘ y k else v)
    else 0
  refine (exchange x inj first).trans ?_
  unfold patched
  apply congrArg uniform
  funext g
  apply congrArg uniform
  funext k
  unfold first
  by_cases h : guard k
  · rw [ite_eq_left h,ite_eq_left h]
    cases real with
    | false => rfl
    | true =>
      simp only [ite_true, uniform_const]
      exact exchange (y k) (safe k h) (fun f v => score (Patch.patch x g k) f k v)
  · rw [ite_eq_right h,ite_eq_right h]

end

/-- Both tables used by the adaptive interpreter are unchanged off the
marked cells. The hypothesis on the F input applies to rejection as well. -/
theorem off_marks (real : Bool) (x : J → X) (y : (J → M) → J → Y)
    (g : X → M) (f : Y → K) (k : J → M) (v : J → K) (a : X) (b : Y)
    (ha : ∀ j, x j ≠ a) (hb : ∀ j, y k j ≠ b) :
    Patch.patch x g k a = g a ∧
    (if real then Patch.patch (y k) f v else f) b = f b := by
  refine ⟨Patch.outside _ _ _ _ ha, ?_⟩
  cases real
  · rfl
  · exact Patch.outside _ _ _ _ hb

/-- The simulated reply takes its suffix from the selected derivation
address, or uses the receiver's fallback when there is no such address. -/
def suffix (g : X → M) (fallback : M) (selected : Option X) :=
  (selected.map g).getD fallback

/-- Agreement on a decapsulation miss for either arm. Only the selected
address and the actual final input are checked. No distinctness of the
fallback and all prospective prekeys is required. -/
theorem reply_off (real : Bool) (x : J → X) (y : (J → M) → J → Y)
    (g : X → M) (f : Y → K) (k : J → M) (v : J → K)
    (fallback : M) (selected : Option X) (finish : M → Y)
    (ha : ∀ j, selected ≠ some (x j))
    (hb : ∀ j, y k j ≠ finish (suffix g fallback selected)) :
    (if real then Patch.patch (y k) f v else f)
      (finish (suffix (Patch.patch x g k) fallback selected)) =
      f (finish (suffix g fallback selected)) := by
  have same : suffix (Patch.patch x g k) fallback selected = suffix g fallback selected := by
    cases selected with
    | none => rfl
    | some a =>
      exact Patch.outside _ _ _ _ (fun j eq => ha j (congrArg some eq.symm))
  rw [same]
  cases real
  · rfl
  · exact Patch.outside _ _ _ _ hb

/-- Dropping the ciphertext body is a sufficient injectivity check. -/
theorem final_injective {C : Type} (body : J → C) (salt : J → S) (k : J → M)
    (h : Function.Injective (fun j => ((),k j,salt j))) :
    Function.Injective (fun j => (body j,salt j,k j)) := by
  intro i j e
  exact h (congrArg (fun a : C × S × M => ((),a.2.2,a.2.1)) e)

/-- Derivation addresses are distinct when the message/salt pairs are. -/
theorem derive_injective {D : Type} (digest : J → D) (salt : J → S) (m : J → M)
    (h : Function.Injective (fun j => ((),m j,salt j))) :
    Function.Injective (fun j => (digest j,m j,salt j)) := by
  intro i j e
  exact h (congrArg (fun a : D × M × S => ((),a.2)) e)

section
variable [Fintype J] [Fintype S] [Nonempty S] [Fintype M] [Nonempty M]

def pairCost (salt : J → S) (t : J → M) : ℝ :=
  if Function.Injective (fun j => ((),t j,salt j)) then 0 else 1

theorem pair_cost :
    uniform (fun s : J → S => uniform fun t : J → M => pairCost s t) ≤
      ((Fintype.card J).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S : ℝ)) := by
  apply le_of_eq_of_le _ (duplicate_mean (fun _ : J => ()) M S)
  let e := Equiv.arrowProdEquivProdArrow J (fun _ => M) (fun _ => S)
  let f := fun t : (J → M) × (J → S) => pairCost t.2 t.1
  trans (∑ t, f (e t)) / (Fintype.card (J → M × S) : ℝ)
  swap
  · apply congrArg (· / (Fintype.card (J → M × S) : ℝ))
    apply sum_congr rfl
    intro t _
    simp [f, e, pairCost, Equiv.arrowProdEquivProdArrow]
  rw [Equiv.sum_comp e f, Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type,
    sum_comm]
  simp only [f,uniform,← sum_div,div_div,Nat.cast_mul]

/-- The message and prekey use the *same* salt in each slot. The total
charge is the sum of their two pair bounds, without independence between
the two collision events. -/
theorem guard_cost :
    uniform (fun s : J → S =>
      (uniform fun m : J → M => pairCost s m) + (uniform fun k : J → M => pairCost s k)) ≤
      2 * (((Fintype.card J).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S : ℝ))) := by
  rw [two_mul]
  have h := pair_cost (J:=J) (S:=S) (M:=M)
  apply le_trans _ (add_le_add h h)
  simp only [uniform, sum_add_distrib, add_div, le_refl]

end
end
end Frodo.Security.QuantumPuncture.Rewind.TwoSwaps

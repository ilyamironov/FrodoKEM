namespace Example

abbrev Agent := Nat → Nat
def build (a : Agent) : Agent := fun n => a (n+1)
def score (a : Agent) := a 0
theorem honest (a : Agent) : score (build a) = a 1 := rfl
theorem irrelevant (a : Agent) : score a = a 0 := rfl
theorem premiseOnly (a : Agent) (_ : score (build a) = 0) : score a = a 0 := rfl
theorem letPremise (a : Agent) : let b := build a; score b = 0 → score a = a 0 := fun _ => rfl
theorem deadLet (a : Agent) : let _b := build a; score a = a 0 := rfl
theorem deadArg (a : Agent) : score ((fun _ : Agent => a) (build a)) = a 0 := rfl

-- As in the real headlines, the named algorithm is bound by a let, with
-- Boolean branches, a legality proof and a bound depending on that proof.
abbrev Branch := Bool
def advantage (a : Agent) (_ : score a = a 0) := score a
def Bound (a : Agent) : Prop := ∃ h : score a = a 0, advantage a h ≤ a 0
structure Report (a : Agent) : Prop where
  ok : Bound a
theorem nested (a : Agent) (_ : Nonempty Agent) (_ : ∃ b : Agent, b = a) :
    ∃ retry : Bool, ∃ bit : Branch, let b := if retry && bit then build a else a
    ∃ legal : score b = b 0, Report b ∧ advantage b legal ≤ b 0 :=
  ⟨true, true, rfl, ⟨⟨rfl, Nat.le_refl _⟩⟩, Nat.le_refl _⟩

def Weak (a : Agent) : Prop := ∃ b : Agent, score b = a 0
theorem viaDef (a : Agent) : Weak a := ⟨a, rfl⟩
theorem viaLet (a : Agent) : let v := a; True ∧ (False ∨ Weak v) := ⟨trivial, Or.inr (viaDef a)⟩
theorem viaNeg : ¬¬ Nonempty Agent := fun h => h ⟨id⟩
theorem viaArrow : (Nonempty Agent → False) → False := fun h => h ⟨id⟩
theorem viaIff (a : Agent) : True ↔ Weak a := ⟨fun _ => viaDef a, fun _ => trivial⟩
theorem viaEq (a : Agent) : Weak a = True := propext (viaIff a).symm
theorem viaIf (a : Agent) (b : Bool) : if b then Weak a else True := by
  split <;> first | exact viaDef a | trivial
theorem viaBool (a : Agent) : ∃ _ : Bool, Weak a := ⟨true, viaDef a⟩
theorem viaProof (a : Agent) : ∃ _ : Weak a, True := ⟨viaDef a, trivial⟩
theorem viaProp : ∃ p : Prop, p := ⟨True, trivial⟩
opaque Concealed : Prop := Nonempty Agent
theorem viaOpaque (h : Concealed) : Concealed := h
structure Wrapped : Prop where
  bad : Nonempty Agent
theorem viaStruct : Wrapped := ⟨⟨id⟩⟩
inductive Packed : Prop where
  | mk : Agent → Packed
inductive Indexed : Nat → Prop where
  | mk : Agent → Indexed 0
theorem viaPacked : Packed := ⟨id⟩
theorem viaIndex : Indexed 0 := .mk id
theorem viaPackedProof : ∃ _ : Packed, True := ⟨viaPacked, trivial⟩

noncomputable def pick (a : Agent) : Agent := Classical.choose (viaDef a)
noncomputable def hidden (a : Agent) := pick a
theorem viaChoice (a : Agent) : score (hidden a) = score (hidden a) := rfl
noncomputable opaque other (a : Agent) : Agent := (viaDef a).choose
theorem viaOther (a : Agent) : score (other a) = score (other a) := rfl
theorem viaBoth (a : Agent) : score (hidden a) = score (hidden a) ∧ other a = other a := ⟨rfl, rfl⟩
noncomputable def unused : Agent := Classical.choice ⟨id⟩
theorem proofChoice (a : Agent) : score (build a) = a 1 := by
  have ex : ∃ y : Nat, y = 0 := ⟨0, rfl⟩
  exact (congrArg (fun _ : Nat => score (build a)) (Classical.choose_spec ex)).trans rfl

end Example

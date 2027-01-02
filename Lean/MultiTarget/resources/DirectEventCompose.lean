import DirectEventDevice

/-! Prepend a layer to a clean suffix, uncomputing just that layer. This
keeps the gate count additive in depth rather than doubling the suffix. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
open QuantumPuncture Structural.Control NormalForm.BitCircuit
open QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {I O J A B H : Type} {n : ℕ}

namespace Wiring
abbrev More (A J B : Type) := A ⊕ J ⊕ B
variable (w : Wiring I O (More A J B) n)

def middle : J ↪ Fin n :=
  ⟨fun j => w.tmp (.inr (.inl j)),fun _ _ e => Sum.inl.inj (Sum.inr.inj (w.tmp.injective e))⟩

theorem disjoint (j : O) (i : J) : w.middle i ≠ w.dst j :=
  (w.far j _).symm

def first : Wiring I J A n where
  src := w.src
  dst := w.middle
  tmp := ⟨fun i => w.tmp (.inl i),fun _ _ e => Sum.inl.inj (w.tmp.injective e)⟩
  apart := fun _ _ => w.away _ _
  away := fun _ _ => w.away _ _
  far := by intro i j; exact w.tmp.injective.ne (by simp)

def second : Wiring J O B n where
  src := w.middle
  dst := w.dst
  tmp := ⟨fun i => w.tmp (.inr (.inr i)),fun _ _ e => Sum.inr.inj (Sum.inr.inj (w.tmp.injective e))⟩
  apart := w.disjoint
  away := by intro i j; exact w.tmp.injective.ne (by simp)
  far := fun _ _ => w.far _ _

theorem first_free (x : Core H n) (h : ∀ j, x.2 (w.tmp j) = false) :
    ∀ j, x.2 (w.first.tmp j) = false := fun _ => h _

theorem second_free (x : Core H n) (h : ∀ j, x.2 (w.tmp j) = false) (y : J → Bool) :
    ∀ j, (add w.middle x y).2 (w.second.tmp j) = false :=
  fun j => (other _ _ _ _ (fun i => w.second.away i j)).trans (h _)

theorem clean_after (x : Core H n) (h : ∀ j, x.2 (w.tmp j) = false) (y : O → Bool) :
    ∀ j, (add w.dst x y).2 (w.first.tmp j) = false :=
  fun j => (other w.dst _ _ _ (fun i => w.far i (.inl j))).trans (h _)

end Wiring

namespace Device
variable {f : Fn I J} {g : Fn J O} (a : Device f) (b : Device g)
    (w : Wiring I O (Wiring.More a.Room J b.Room) n)

def joined (H : Type) :=
  a.emit w.first H ++ b.emit w.second H ++ undo (a.emit w.first H)

theorem joined_ok [Fintype H] (x : Core H n) (h : ∀ j, x.2 (w.tmp j) = false)
    (s : State (Core H n)) :
    chain (joined a b w H) s (add w.dst x (g (f (x.2 ∘ w.src)))) = s x := by
  let u := f (x.2 ∘ w.src)
  let y := add w.middle x u
  let z := add w.dst x (g u)
  have step1 : chain (a.emit w.first H) s y = s x := a.ok w.first x (w.first_free x h) s
  have step2 := b.ok w.second y (w.second_free x h u) (chain (a.emit w.first H) s)
  have rs : y.2 ∘ w.second.src = u :=
    clear_read w.middle x u (fun _ => h _)
  rw [rs,step1] at step2
  let ψ := chain (b.emit w.second H) (chain (a.emit w.first H) s)
  have step3 := a.ok w.first z (w.clean_after x h (g u)) ((chain (a.emit w.first H)).symm ψ)
  have rr : z.2 ∘ w.first.src = x.2 ∘ w.src :=
    read_away w.dst w.src w.apart x _
  rw [LinearIsometryEquiv.apply_symm_apply,rr] at step3
  have key : add w.first.dst z (f (x.2 ∘ w.src)) = add w.second.dst y (g u) :=
    (add_commute w.dst w.middle w.disjoint x (g u) u).symm
  rw [key] at step3
  rw [joined,chain_cat,chain_cat,chain_undo,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  exact step3.symm.trans step2

variable [Fintype J] [Rank J]

def prepend : Device (fun bits => g (f bits)) where
  Room := Wiring.More a.Room J b.Room
  finite := by
    letI := a.finite
    letI := b.finite
    exact inferInstanceAs (Fintype (a.Room ⊕ J ⊕ b.Room))
  rank := by
    letI := a.finite
    letI := b.finite
    letI := a.rank
    letI := b.rank
    exact inferInstanceAs (Rank (a.Room ⊕ J ⊕ b.Room))
  gates := a.gates + b.gates + a.gates
  emit w H := joined a b w H
  length w H := by
    rw [joined,List.length_append,List.length_append,undo,List.length_map,List.length_reverse]
    exact Nat.add_le_add (Nat.add_le_add (a.length _ _) (b.length _ _)) (a.length _ _)
  plain w H g h := by
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact a.plain _ _ _ h
      · exact b.plain _ _ _ h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have p := a.plain _ H i (List.mem_reverse.mp hi)
      cases i <;> exact p
  ok w _ _ x h s := joined_ok a b w x h s

theorem prepend_gates : (a.prepend b).gates = a.gates + b.gates + a.gates := rfl

theorem prepend_bits : (a.prepend b).bits = a.bits + (Fintype.card J + b.bits) := by
  let _ := a.finite
  let _ := b.finite
  change Fintype.card (a.Room ⊕ J ⊕ b.Room) = _
  rw [Fintype.card_sum,Fintype.card_sum]
  rfl
end Device

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware

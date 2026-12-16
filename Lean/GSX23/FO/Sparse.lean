import FO.Circuit

/-!
# Support of the simulator's private database

A query to the randomness oracle can touch one addressed cell. Both
reflections of that query use the same address because the response
permutation leaves the address fixed. Every other simulation step preserves
each database row. The bound therefore applies to every prefix, including
intermediate states partway through a randomness call.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R W X Y : Type} [Fintype M]
def populated (d : DB M R) : Finset M :=
  Finset.univ.filter (fun m => d m ≠ none)
def Sparse (n : ℕ) (u : St M R W) : Prop :=
  ∀ d w, n < (populated d).card → u (d,w) = 0

lemma sparse_blank (u : Vec W) : Sparse 0 (blank (M:=M) (R:=R) u) := by
  intro d w hd
  unfold blank
  apply ite_eq_right
  intro he
  subst d
  simp [populated] at hd

variable {n : ℕ} {u : St M R W}

lemma Sparse.read (hu : Sparse n u) (a : Probe X Y W) (f : DB M R → X → Y) :
    Sparse n (readDB a f u) := fun d _ h => hu d _ h

lemma Sparse.gate [Fintype W] (hu : Sparse n u) {A : Vec W → Vec W} (hA : Iso A) :
    Sparse n (row A u) := by
  intro d w hd
  have hz : A 0 = 0 := by simpa using hA.1 0 0
  have e : (fun w => u (d,w)) = 0 := by funext w; exact hu d w hd
  simp [row, e, hz]

section Packing

/-- Tables with at most n nonblank cells. -/
abbrev BoundedDB (M R : Type) [Fintype M] (n : ℕ) :=
  {d : DB M R // (populated d).card ≤ n}

private def indices (d : DB M R) : (populated d) ≃ Fin (populated d).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- An injection into n slots, each carrying either an (address,label) pair
or a padding marker. No efficiency property of this enumeration is assumed. -/
def packTable (d : BoundedDB M R n) (i : Fin n) : Option (M × R) :=
  if h : i.val < (populated d.val).card then
    let x := (indices d.val).symm ⟨i.val,h⟩
    (d.val x.val).map (fun r => (x.val,r))
  else none

private lemma packing (d : BoundedDB M R n) (x : M) (r : R) :
    (∃ i, packTable d i = some (x,r)) ↔ d.val x = some r := by
  constructor
  · rintro ⟨i,hi⟩
    unfold packTable at hi
    split at hi
    · obtain ⟨s, hs, hxr⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨hx,hr⟩ := Prod.mk.inj hxr
      rwa [hx,hr] at hs
    · contradiction
  · intro h
    let x' : populated d.val := ⟨x, by simp [populated,h]⟩
    let i := indices d.val x'
    refine ⟨i.castLE d.property, ?_⟩
    have hi : (i.castLE d.property).val < (populated d.val).card := i.isLt
    rw [packTable, dite_eq_left hi]
    change (d.val ((indices d.val).symm (indices d.val x')).val).map _ = some (x,r)
    rw [Equiv.symm_apply_apply]
    simp [x', h, i]

theorem packTable_injective : Function.Injective (packTable (M:=M) (R:=R) (n:=n)) := by
  intro d e h
  apply Subtype.ext
  funext x
  apply Option.ext
  intro r
  rw [← packing d x r, ← packing e x r, h]

end Packing

variable [DecidableEq M] [Fintype R]

theorem boundedDB_card (n : ℕ) :
    Fintype.card (BoundedDB M R n) ≤ (Fintype.card M * Fintype.card R + 1)^n := by
  simpa [Fintype.card_fun] using
    Fintype.card_le_of_injective _ (packTable_injective (M:=M) (R:=R) (n:=n))
omit [Fintype R] in
private lemma card_update (d : DB M R) (x : M) (r : Option R) :
    (populated d).card ≤ (populated (Function.update d x r)).card + 1 := by
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le x (populated (Function.update d x r)))
  intro y hy
  by_cases he : y = x
  · simp [he]
  · exact Finset.mem_insert_of_mem (by simpa [populated, Function.update_of_ne he] using hy)

omit [Fintype M] in
private lemma rot_vanish (a : W → Option M) (x : M) (d : DB M R) (w : W)
    (ha : a w = some x) (hu : ∀ r, u (Function.update d x r,w) = 0) :
    rot a u (d,w) = 0 := by
  simpa [rot, ha, reflectCell, hu] using hu (d x)

lemma Sparse.rot_step (hu : Sparse n u) (a : W → Option M) :
    Sparse (n+1) (rot a u) := by
  intro d w h
  cases ha : a w with
  | none =>
    simp only [rot, ha]
    exact hu d w (by omega)
  | some x =>
    apply rot_vanish a x d w ha
    intro r
    exact hu _ _ (by have := card_update d x r; omega)

lemma Sparse.g (hu : Sparse n u) (test : M → Prop) (g : M → R) (a : Probe M R W) :
    Sparse (n+1) (gOp test g a u) := by
  intro d w h
  let f := fun d : DB M R => fun x => if test x then some (g x) else d x
  by_cases ht : test (a.addr w)
  · simp only [gOp, rot, readDB, gAddr, show a.withBlank.addr = a.addr from rfl, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed, ht, ite_true]
    exact hu d _ (by omega)
  · change rot (gAddr test a) (readDB a.withBlank f (rot (gAddr test a) u)) (d,w) = 0
    apply rot_vanish _ (a.addr w) _ _ (by simp [gAddr,ht])
    intro r
    unfold readDB
    apply rot_vanish _ (a.addr w) _ _ (by simp [gAddr,show a.withBlank.addr = a.addr from rfl, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed,ht])
    intro s
    rw [Function.update_idem]
    exact hu _ _ (by have := card_update d (a.addr w) s; omega)

variable {C K : Type} [Fintype W]

/-- Each basis database with nonzero amplitude has at most one entry per
preceding randomness query. This includes superpositions of query addresses. -/
theorem sparse_sim (s : Program M R C K W) (test : M → Prop) (g : M → R) (H : M → K)
    (answer : DB M R → C → Option K) (v : Vec W) :
    Sparse (s.countP Gate.isG) (execute s (simGate test g H answer) (blank v)) := by
  induction s using List.reverseRecOn with
  | nil => exact sparse_blank v
  | append_singleton s t ih =>
    simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.countP_append, List.countP_singleton]
    cases t with
    | localOp A hA => exact ih.gate hA
    | coins a => exact ih.g test g a
    | hash a => exact ih.read a (fun _ => H)
    | decap a => exact ih.read a answer

end FO

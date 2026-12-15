import Selector.Multiplex

/-!
# A single source query cap for the two public simulations

The oracle domain is K ⊕ R as in GHSFrodo.Table. One query returns the
cell at one tagged address. Controls and mixed tags are allowed. The
source program must be uniform in the expansion table. In particular
preparation and adversary-controlled routing must obey the same rules.

The monitor takes the challenge list as fixed input. A cache indexed by
compressed G addresses supplies expanded words to extraction. See
Selector.Cache for the amplitude identities. The selector has no cache
requirement because the encryption subtable is fixed in its hiding game.
Neither simulation charges an extra *key* query for a challenge.
-/
noncomputable section
namespace GHS25.Selector
open Multiplex
open scoped Classical

namespace Multiplex

variable {X V H : Type} [Fintype H] {U G : (X → V) → Unitary H} {q r : ℕ}

theorem Calls.append (h : Calls U q) (k : Calls G r) :
    Calls (fun T => (U T).trans (G T)) (q + r) := by
  induction k with
  | fixed A =>
    cases h with
    | fixed B => exact .fixed (B.trans A)
    | step prev C addr loc =>
      exact prev.step (fun T => (C T).trans A) addr
        (fun T T' ψ hz => congrArg A (loc T T' ψ hz))
  | step _ A addr loc ih => exact ih.step A addr loc

theorem Reversible.append (h : Reversible U q) (k : Reversible G r) :
    Reversible (fun T => (U T).trans (G T)) (q+r) :=
  ⟨h.forward.append k.forward, by rw [Nat.add_comm]; exact k.backward.append h.backward⟩

theorem Reversible.constant (A : Unitary H) :
    Reversible (X:=X) (V:=V) (fun _ => A) 0 := ⟨.fixed _, .fixed _⟩

theorem Reversible.one {addr back : H → X} (hu : localAt U addr)
    (hv : localAt (fun T => (U T).symm) back) : Reversible U 1 :=
  ⟨(Calls.fixed (LinearIsometryEquiv.refl ℂ _)).step U addr hu,
   (Calls.fixed (LinearIsometryEquiv.refl ℂ _)).step _ back hv⟩

/-- A public change in the order of the wires. -/
def relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (W : Unitary B) : Unitary A :=
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  (D.trans W).trans D.symm

theorem Calls.relabelled {A : Type} [Fintype A] (e : A ≃ H) (h : Calls U q) :
    Calls (fun T => relabel e (U T)) q := by
  induction h with
  | fixed F => exact .fixed (relabel e F)
  | @step W n prev F addr loc ih =>
    let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    have localStep : localAt (fun T => relabel e (F T)) (addr ∘ e) := by
      intro T T' ψ same
      have agree (b : H) (nz : D ψ b ≠ 0) : T (addr b) = T' (addr b) := by
        have off : ψ (e.symm b) ≠ 0 := nz
        simpa using same (e.symm b) off
      exact congrArg D.symm (loc T T' (D ψ) agree)
    have eq : (fun T => relabel e ((W T).trans (F T))) =
        (fun T => (relabel e (W T)).trans (relabel e (F T))) := by
      funext T
      apply LinearIsometryEquiv.ext
      intro v
      simp only [relabel, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [eq]
    exact ih.step _ _ localStep

theorem Reversible.relabelled {A : Type} [Fintype A] (e : A ≃ H) (h : Reversible U q) :
    Reversible (fun T => relabel e (U T)) q :=
  ⟨h.forward.relabelled e, h.backward.relabelled e⟩

end Multiplex

namespace Budget

/-- Counted in either direction of a single pass. -/
def monitor (qXOF g : ℕ) := qXOF + 2*g

/-- Counted after fixing the encryption part of the table. -/
def selector (qXOF : ℕ) := qXOF

abbrev Table (K R V : Type) := (K ⊕ R) → V
def join {K R V : Type} (E : R → V) (T : K → V) : Table K R V := Sum.elim T E

variable {K R V H : Type} [Fintype H]

/-- Source oracle instruction, with one address on each basis input. -/
structure Oracle (G : Table K R V → Unitary H) where
  addr : H → K ⊕ R
  back : H → K ⊕ R
  fwd : localAt G addr
  rev : localAt (fun T => (G T).symm) back

theorem local_restrict [Nonempty K] {G : Table K R V → Unitary H}
    {a : H → K ⊕ R} (loc : localAt G a) (E : R → V) :
    localAt (fun T => G (join E T)) (fun i => (a i).elim id (fun _ => Classical.arbitrary K)) := by
  intro T T' ψ eq
  apply loc
  intro i hi
  have he := eq i hi
  cases h : a i with
  | inl k => simpa only [h, Sum.elim_inl, id_eq, join] using he
  | inr r => rfl

/-- The monitor uses one call for an adversarial oracle gate, and an
erase/restore pair around a G port. Fixed operations include tape reads,
the masked first-match scan on the cache, H gates and transcript updates.
A label carried unchanged across a sum of branches permits parallel
padding to the maximum budgets. -/
inductive Monitor (K R V : Type) :
    {H : Type} → [Fintype H] → (Table K R V → Unitary H) → ℕ → ℕ → Prop
  | publicGate {H : Type} [Fintype H] (A : Unitary H) : Monitor K R V (fun _ => A) 0 0
  | adversary {H : Type} [Fintype H] {U : Table K R V → Unitary H} (src : Oracle U) :
      Monitor K R V U 1 0
  | read {H : Type} [Fintype H] {L : Table K R V → Unitary H} (gate : Oracle L) (G : Unitary H) :
      Monitor K R V (fun T => ((L T).trans G).trans (L T)) 0 1
  | seq {H : Type} [Fintype H] {U W : Table K R V → Unitary H} {x y g h : ℕ}
      (a : Monitor K R V U x g) (b : Monitor K R V W y h) :
      Monitor K R V (fun T => (U T).trans (W T)) (x+y) (g+h)
  | reindex {H A : Type} [Fintype H] [Fintype A] {U : Table K R V → Unitary H}
      {x g : ℕ} (e : A ≃ H) (a : Monitor K R V U x g) :
      Monitor K R V (fun T => relabel e (U T)) x g
  | branches {J H : Type} [Fintype J] [Fintype H] (F : J → Table K R V → Unitary H)
      {xs gs : J → ℕ} {x g : ℕ} (a : ∀ j, Monitor K R V (F j) (xs j) (gs j))
      (hx : ∀ j, xs j ≤ x) (hg : ∀ j, gs j ≤ g) :
      Monitor K R V (fun T => block (fun j => F j T)) x g

/-- The public prefix may use the fixed encryption table in arbitrary
computations. Only adversarial oracle gates can touch the key tag. -/
inductive Prefix (K R V : Type) :
    {H : Type} → [Fintype H] → (Table K R V → Unitary H) → ℕ → Prop
  | localGate {H : Type} [Fintype H] (A : (R → V) → Unitary H) :
      Prefix K R V (fun T => A (fun r => T (.inr r))) 0
  | adversary {H : Type} [Fintype H] {U : Table K R V → Unitary H} (src : Oracle U) :
      Prefix K R V U 1
  | seq {H : Type} [Fintype H] {U W : Table K R V → Unitary H} {x y : ℕ}
      (a : Prefix K R V U x) (b : Prefix K R V W y) :
      Prefix K R V (fun T => (U T).trans (W T)) (x+y)
  | branches {J H : Type} [Fintype J] [Fintype H] (F : J → Table K R V → Unitary H)
      {xs : J → ℕ} {x : ℕ} (a : ∀ j, Prefix K R V (F j) (xs j)) (hx : ∀ j, xs j ≤ x) :
      Prefix K R V (fun T => block (fun j => F j T)) x

variable [Nonempty K] {U : Table K R V → Unitary H} {x g : ℕ}

theorem Monitor.bound (h : Monitor K R V U x g) : Reversible U (monitor x g) := by
  induction h with
  | publicGate A => exact Reversible.constant A
  | adversary o => exact Reversible.one o.fwd o.rev
  | read o G =>
    have h := Reversible.one o.fwd o.rev
    exact (h.append (Reversible.constant G)).append h
  | seq a b ha hb =>
    unfold monitor at *
    rw [show ∀ x y g h : ℕ, x+y+2*(g+h) = x+2*g+(y+2*h) from by intros; omega]
    exact ha.append hb
  | reindex e _ ih => exact ih.relabelled e
  | @branches J H _ _ F xs gs x g a hx hg ih =>
    exact Reversible.mux F (fun j => monitor (xs j) (gs j)) ih
      (fun j => by unfold monitor; have := hx j; have := hg j; omega)

theorem Prefix.bound (h : Prefix K R V U x) (E : R → V) :
    Reversible (fun T => U (join E T)) (selector x) := by
  induction h with
  | localGate A => exact Reversible.constant (A E)
  | adversary o => exact Reversible.one (local_restrict o.fwd E) (local_restrict o.rev E)
  | seq a b ha hb => exact ha.append hb
  | @branches J H _ _ F xs x a hx ih =>
    exact Reversible.mux (fun j T => F j (join E T)) xs ih hx

theorem Monitor.capped {qXOF qG : ℕ} (h : Monitor K R V U x g)
    (hx : x ≤ qXOF) (hg : g ≤ qG) : Reversible U (monitor qXOF qG) := by
  have le : monitor x g ≤ monitor qXOF qG := by unfold monitor; omega
  exact ⟨h.bound.forward.pad le, h.bound.backward.pad le⟩

theorem Prefix.capped {qXOF : ℕ} (h : Prefix K R V U x)
    (hx : x ≤ qXOF) (E : R → V) : Reversible (fun T => U (join E T)) (selector qXOF) :=
  ⟨(h.bound E).forward.pad hx, (h.bound E).backward.pad hx⟩

end Budget
end GHS25.Selector

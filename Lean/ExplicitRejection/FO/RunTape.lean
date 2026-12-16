import FO.RevScan
import FO.Bank

/-!
# Reversible tape operations

A fixed-length controlled scan uses the same gate index for every value
of its control register. A box swap uses a separate gate for each tape
word plus one for the coin register. These operations act on all physical
labels, including malformed tapes.
-/
noncomputable section
namespace FO.Poly.Rev
variable {M R C U V : Type} {q : ℕ}

/-- Lift each gate of an equal-length family to a controlled permutation. -/
def controlledList (n : ℕ) (s : U → Gates V) (hs : ∀ u, (s u).length = n) :
    Gates (U × V) :=
  (List.ofFn fun i : Fin n => fun u => (s u).get (i.cast (hs u).symm)).map controlled

@[simp] lemma controlledList_length (n : ℕ) (s : U → Gates V) (hs : ∀ u, (s u).length = n) :
    (controlledList n s hs).length = n := by
  simp [controlledList]

lemma controlledList_correct (n : ℕ) (s : U → Gates V) (hs : ∀ u, (s u).length = n)
    (u : U) (v : V) : run (controlledList n s hs) (u,v) = (u,run (s u) v) := by
  rw [controlledList, run_control, List.map_ofFn]
  have h := List.ofFn_congr (hs u) (s u).get
  rw [List.ofFn_get] at h
  exact congrArg (fun l => (u,run l v)) h.symm

abbrev Register (M R V : Type) (q : ℕ) := Box M R q × V × Box M R q

private def wordSwapFn (i : Fin q) (z : Register M R V q) : Register M R V q :=
  ((Function.update z.1.1 i (z.2.2.1 i),z.1.2),z.2.1,
    (Function.update z.2.2.1 i (z.1.1 i),z.2.2.2))

def wordSwap (i : Fin q) : Equiv.Perm (Register M R V q) :=
  Function.Involutive.toPerm (wordSwapFn i) (by
    intro z
    simp [wordSwapFn])

def coinSwap : Equiv.Perm (Register M R V q) :=
  Function.Involutive.toPerm
    (fun z => ((z.1.1,z.2.2.2),z.2.1,(z.2.2.1,z.1.2))) (fun _ => rfl)

def boxSwap (q : ℕ) : Gates (Register M R V q) :=
  ((List.finRange q).map wordSwap) ++ [coinSwap]

lemma boxSwap_length (q : ℕ) :
    (boxSwap (M:=M) (R:=R) (V:=V) q).length = q+1 := by
  simp [boxSwap]

private lemma run_wordSwaps (l : List (Fin q)) (hl : l.Nodup)
    (b c : Box M R q) (z : V) :
    run (l.map wordSwap) (b,z,c) =
      (((fun i => if i ∈ l then c.1 i else b.1 i),b.2), z,
        ((fun i => if i ∈ l then b.1 i else c.1 i),c.2)) := by
  induction l generalizing b c with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have h : wordSwap i (b,z,c) = wordSwapFn i (b,z,c) := rfl
    rw [List.map_cons, run_cons, h, wordSwapFn, ih hl]
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor <;> funext j <;> by_cases e : j = i
    all_goals first | (subst j; simp [hi]) | simp [e,Function.update_of_ne]

lemma boxSwap_correct (b c : Box M R q) (z : V) :
    run (boxSwap q) (b,z,c) = (c,z,b) := by
  rw [boxSwap, run_append, run_wordSwaps _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, ↓reduceIte, run_cons, run_nil]
  rfl

def blankHistory (M R : Type) (q : ℕ) : History (Buffer M R q) q :=
  fun _ => zeroBuffer M R q

section
variable [LinearOrder M]

def scratchScan (q : ℕ) (x : M) : Gates (Register M R (History (Buffer M R q) q) q) :=
  controlledList _ (swapScan x) (swapScan_length x)

lemma scratchScan_correct (x : M) (b c : Box M R q) :
    run (scratchScan q x) (b, blankHistory M R q, c) =
      (b, blankHistory M R q, mix (swapFn x b) c) := by
  unfold blankHistory
  rw [scratchScan, controlledList_correct, swapScan_correct]

def exchangeScan (q : ℕ) (x : M) : Gates (Register M R (History (Buffer M R q) q) q) :=
  scratchScan q x ++ boxSwap q ++ scratchScan q x

theorem exchangeScan_correct (x : M) (b c : Box M R q) :
    run (exchangeScan q x) (b, blankHistory M R q, c) =
      ((exchange x (b,c)).1, blankHistory M R q, (exchange x (b,c)).2) := by
  rw [exchangeScan, run_append, run_append, scratchScan_correct, boxSwap_correct,
      scratchScan_correct]
  rfl

theorem exchangeScan_length (q : ℕ) (x : M) :
    (exchangeScan (R:=R) q x).length =
      2 * (2 * (q+1) * (2*q+1) + (q+1)) + (q+1) := by
  simp only [exchangeScan, List.length_append, boxSwap_length, scratchScan, controlledList_length]
  omega

end

section
variable [DecidableEq M]

def readTape (q : ℕ) (x : M) : Gates (Tape M R q × History (Option R) q × Option R) :=
  controlledList _ (readScan x) (readScan_length x)

theorem readTape_correct (x : M) (t : Tape M R q) :
    run (readTape q x) (t, fun _ => none, none) =
      (t, fun _ => none, findKey x (unpack t)) := by
  rw [readTape, controlledList_correct, readScan_correct, toggle_zero]

theorem readTape_clear (x : M) (t : Tape M R q) :
    run (readTape q x) (t, fun _ => none, findKey x (unpack t)) =
      (t, fun _ => none, none) := by
  rw [readTape, controlledList_correct, readScan_correct]
  simp [toggle]

theorem readTape_length (q : ℕ) (x : M) :
    (readTape (R:=R) q x).length = 2 * (q+1) + 1 := by
  rw [readTape, controlledList_length]

end

variable [DecidableEq C]

def routeTape (q : ℕ) (E : M → R → C) (c0 c : C) :
    Gates (Tape M R q × History (Option M) q × Option M) :=
  controlledList _ (routeScan E c0 c) (routeScan_length E c0 c)

theorem routeTape_correct (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    run (routeTape q E c0 c) (t, fun _ => none, none) =
      (t, fun _ => none, route E c0 c t) := by
  rw [routeTape, controlledList_correct, routeScan_correct, toggle_zero]

theorem routeTape_clear (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    run (routeTape q E c0 c) (t, fun _ => none, route E c0 c t) =
      (t, fun _ => none, none) := by
  rw [routeTape, controlledList_correct, routeScan_correct]
  simp [toggle]

theorem routeTape_length (q : ℕ) (E : M → R → C) (c0 c : C) :
    (routeTape q E c0 c).length = 2 * (q+1) + 1 := by
  rw [routeTape, controlledList_length]

end FO.Poly.Rev

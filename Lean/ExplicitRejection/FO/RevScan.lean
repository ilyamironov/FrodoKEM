import FO.Reversible
import FO.Word

/-!
# Word gates for reversible tape scans

A gate has one target word. It interchanges the empty word and the
computed value, leaving all other values unchanged. The circuit for a
tape write has one gate for each physical position. The iterate has one
gate for each word of the next buffer and uses the preceding buffer
as a read-only control. The input tape, query address and cell value
are read-only throughout the scan.
-/
noncomputable section
namespace FO.Poly
open Rev
variable {M R C A U : Type} {q : ℕ}

open scoped Classical in
def toggle (v : Option A) : Equiv.Perm (Option A) := Equiv.swap none v

@[simp] lemma toggle_zero (v : Option A) : toggle v none = v := by
  simp [toggle]

@[simp] lemma toggle_twice (v z : Option A) : toggle v (toggle v z) = z := by
  simp [toggle]

def slotGate (i : Fin q) (v : Option (M × R)) : Equiv.Perm (Tape M R q) where
  toFun t j := if j = i then toggle v (t j) else t j
  invFun t j := if j = i then toggle v (t j) else t j
  left_inv t := by funext j; by_cases h : j = i <;> simp [h]
  right_inv t := by funext j; by_cases h : j = i <;> simp [h]

private lemma slots_correct (l : List (Fin q)) (hl : l.Nodup) (v u : Tape M R q)
    (j : Fin q) :
    run (l.map (fun i => slotGate i (v i))) u j =
      if j ∈ l then toggle (v j) (u j) else u j := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, run_cons, ih hl]
    by_cases hj : j = i
    · subst j; simp [hi, slotGate]
    · simp [hj, slotGate]

def tapeGates (f : U → Tape M R q) : List (U → Equiv.Perm (Tape M R q)) :=
  (List.finRange q).map (fun i b => slotGate i (f b i))

@[simp] lemma tapeGates_length (f : U → Tape M R q) : (tapeGates f).length = q := by
  simp [tapeGates]

lemma tapeGates_correct (f : U → Tape M R q) (b : U) (u : Tape M R q) :
    run ((tapeGates f).map (· b)) u = fun i => toggle (f b i) (u i) := by
  funext j
  simpa [tapeGates, Function.comp_def] using
    slots_correct (List.finRange q) (List.nodup_finRange q) (f b) u j

def zeroBuffer (M R : Type) (q : ℕ) : Buffer M R q :=
  ⟨fun _ => none, fun _ => none, none⟩

def onRaw (p : Equiv.Perm (Tape M R q)) : Equiv.Perm (Buffer M R q) where
  toFun u := {u with raw := p u.raw}
  invFun u := {u with raw := p.symm u.raw}
  left_inv u := by simp
  right_inv u := by simp

def onChanged (p : Equiv.Perm (Tape M R q)) : Equiv.Perm (Buffer M R q) where
  toFun u := {u with changed := p u.changed}
  invFun u := {u with changed := p.symm u.changed}
  left_inv u := by simp
  right_inv u := by simp

def onFound (p : Equiv.Perm (Option R)) : Equiv.Perm (Buffer M R q) where
  toFun u := {u with found := p u.found}
  invFun u := {u with found := p.symm u.found}
  left_inv u := by simp
  right_inv u := by simp

def bufferGates (f : U → Buffer M R q) : List (U → Equiv.Perm (Buffer M R q)) :=
  (tapeGates (fun b => (f b).raw)).map (fun g b => onRaw (g b)) ++
  (tapeGates (fun b => (f b).changed)).map (fun g b => onChanged (g b)) ++
  [fun b => onFound (toggle (f b).found)]

@[simp] lemma bufferGates_length (f : U → Buffer M R q) :
    (bufferGates f).length = 2*q+1 := by
  simp [bufferGates]; omega

lemma bufferGates_correct (f : U → Buffer M R q) (b : U) :
    run ((bufferGates f).map (· b)) (zeroBuffer M R q) = f b := by
  let e : Tape M R q := fun _ => none
  let a := tapeGates (fun u => (f u).raw)
  let c := tapeGates (fun u => (f u).changed)
  have ha := run_map (a.map (· b)) onRaw (fun r => Buffer.mk r e none)
    (fun _ _ => rfl) e
  have hc := run_map (c.map (· b)) onChanged (fun t => Buffer.mk (f b).raw t none)
    (fun _ _ => rfl) e
  have ha' : run (a.map (· b)) e = (f b).raw := by
    simp [a, tapeGates_correct, e]
  have hc' : run (c.map (· b)) e = (f b).changed := by
    simp [c, tapeGates_correct, e]
  rw [ha'] at ha
  rw [hc'] at hc
  simp only [List.map_map, Function.comp_def] at ha hc
  simp only [bufferGates, List.map_append, run_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, run_cons, run_nil]
  change onFound _ (run (c.map _) (run (a.map _) ⟨e,e,none⟩)) = _
  rw [ha,hc]
  simp [onFound]

def boxGates (f : U → Box M R q) : List (U → Equiv.Perm (Box M R q)) :=
  (tapeGates (fun b => (f b).1)).map (fun g b => Rev.left (g b)) ++
  [fun b => Rev.right (toggle (f b).2)]

@[simp] lemma boxGates_length (f : U → Box M R q) :
    (boxGates f).length = q+1 := by simp [boxGates]

lemma boxGates_correct (f : U → Box M R q) (b : U) (z : Box M R q) :
    run ((boxGates f).map (· b)) z = mix (f b) z := by
  obtain ⟨z,v⟩ := z
  have h := run_left ((tapeGates (fun u => (f u).1)).map (· b)) z v
  rw [tapeGates_correct] at h
  simp only [List.map_map, Function.comp_def] at h
  simp only [boxGates, List.map_append, run_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, run_cons, run_nil, h]
  simp [Rev.right, mix, toggle, Equiv.swap_apply_def]
  funext i; split_ifs <;> rfl

open Word

def readScan [DecidableEq M] (x : M) (t : Tape M R q) :
    Gates (History (Option R) q × Option R) :=
  scan [Equiv.refl _] (fun a => [fun s => toggle (compiledRead x a s)]) [toggle] t

theorem readScan_length [DecidableEq M] (x : M) (t : Tape M R q) :
    (readScan x t).length = 2*(q+1)+1 := by
  rw [readScan, scan_length _ _ _ _ 1 (fun _ => rfl)]
  simp [Nat.add_comm]

theorem readScan_correct [DecidableEq M] (x : M) (t : Tape M R q) (z : Option R) :
    run (readScan x t) (fun _ => none,z) =
      (fun _ => none,toggle (findKey x (unpack t)) z) := by
  rw [readScan, scan_correct _ _ _ _ none none (readStep x) rfl
    (by intros; simp [compiledRead_eq]) z, fold_find]
  rfl

def routeScan [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    Gates (History (Option M) q × Option M) :=
  scan [Equiv.refl _] (fun a => [fun s => toggle (compiledMatch E c a s)])
    [fun s => toggle (if c = c0 then none else s)] t

theorem routeScan_length [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    (routeScan E c0 c t).length = 2*(q+1)+1 := by
  rw [routeScan, scan_length _ _ _ _ 1 (fun _ => rfl)]
  simp [Nat.add_comm]

theorem routeScan_correct [DecidableEq C] (E : M → R → C) (c0 c : C)
    (t : Tape M R q) (z : Option M) :
    run (routeScan E c0 c t) (fun _ => none,z) =
      (fun _ => none,toggle (route E c0 c t) z) := by
  rw [routeScan, scan_correct _ _ _ _ none none (matchStep E c) rfl
    (by intros; simp [compiledMatch_eq]) z, fold_match]
  rfl

def swapScan [LinearOrder M] (x : M) (b : Box M R q) :
    Gates (History (Buffer M R q) q × Box M R q) :=
  scan ((bufferGates (fun _ : Unit => compiledInit q x b.2)).map (· ()))
    (fun a => bufferGates (compiledStep x b.2 a))
    (boxGates (fun u => (u.changed,u.found))) b.1

theorem swapScan_length [LinearOrder M] (x : M) (b : Box M R q) :
    (swapScan x b).length = 2*(q+1)*(2*q+1) + (q+1) := by
  rw [swapScan, scan_length _ _ _ _ (2*q+1) (fun _ => bufferGates_length _)]
  simp only [List.length_map, bufferGates_length, boxGates_length]
  rw [Nat.mul_assoc, Nat.succ_mul q, Nat.add_comm (q * _)]

theorem swapScan_correct [LinearOrder M] (x : M) (b z : Box M R q) :
    run (swapScan x b) (fun _ => zeroBuffer M R q,z) =
      (fun _ => zeroBuffer M R q,mix (swapFn x b) z) := by
  rw [swapScan, scan_correct _ _ _ _ (zeroBuffer M R q) (init q x b.2) (step x b.2)
    (by rw [bufferGates_correct, compiledInit_eq])
    (by intros; rw [bufferGates_correct, compiledStep_eq]) z, boxGates_correct]
  rw [← fold_swap x b]

end FO.Poly

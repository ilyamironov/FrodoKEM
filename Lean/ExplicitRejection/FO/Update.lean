import FO.WordBridge

/-!
# Expanding the controlled writes of the three scans

A block records concrete reversible code, its fixed cost, its effect on
the addressed words and the return of its private workspace. A port embeds
one such update at a statically chosen field or slot. The lists of blocks
below project to the actual lists used by the suffix scan compiler, for
arbitrary controls and targets. All inverse blocks have the same cost.
-/
noncomputable section
namespace FO.Poly.Update
open Rev Word
variable {X S A W M R C : Type} {q : ℕ}

/-- Read and replace one statically selected field. -/
structure Port (S A : Type) where
  get : S → A
  put : S → A → S
  get_put : ∀ z a, get (put z a) = a
  put_get : ∀ z, put z (get z) = z
  put_put : ∀ z a b, put (put z a) b = put z b

namespace Port
variable (r : Port S A)

def place (z : S) (v : W × A) : W × S := (v.1, r.put z v.2)

def act (p : Equiv.Perm (W × A)) (u : W × S) : W × S :=
  r.place u.2 (p (u.1,r.get u.2))

lemma act_place (p : Equiv.Perm (W × A)) (z : S) (v : W × A) :
    r.act p (r.place z v) = r.place z (p v) := by
  simp only [act, place, get_put, put_put]

def lift (p : Equiv.Perm (W × A)) : Equiv.Perm (W × S) where
  toFun := r.act p
  invFun := r.act p.symm
  left_inv u := by simp [act,place,get_put,put_put,put_get]
  right_inv u := by simp [act,place,get_put,put_put,put_get]

theorem run_lift (ps : Gates (W × A)) (w : W) (z : S) :
    run (ps.map r.lift) (w,z) = r.place z (run ps (w,r.get z)) := by
  have h := run_map ps r.lift (r.place z) (fun p => r.act_place p z) (w,r.get z)
  simpa only [place, put_get] using h

end Port

/-- The number of instructions is fixed before receiving any controls. -/
structure Block (X S : Type) where
  Work : Type
  start : Work
  code : X → Gates (Work × S)
  gate : X → Equiv.Perm S
  cost : ℕ
  length : ∀ x, (code x).length = cost
  correct : ∀ x z, run (code x) (start,z) = (start,gate x z)
  bound : cost ≤ 63

namespace Block

def frame (b : Block X A) (r : Port S A) (g : X → Equiv.Perm S)
    (h : ∀ x z, r.put z (b.gate x (r.get z)) = g x z) : Block X S where
  Work := b.Work
  start := b.start
  code x := (b.code x).map r.lift
  gate := g
  cost := b.cost
  length x := by rw [List.length_map,b.length]
  correct x z := by rw [r.run_lift, b.correct]; simp only [Port.place,h]
  bound := b.bound

def single (g : X → Equiv.Perm S) : Block X S where
  Work := Unit
  start := ()
  code x := [Rev.right (g x)]
  gate := g
  cost := 1
  length _ := rfl
  correct _ _ := rfl
  bound := by decide

theorem inverse_correct (b : Block X S) (x : X) (z : S) :
    run ((b.code x).reverse.map Equiv.symm) (b.start,z) = (b.start,(b.gate x).symm z) := by
  have h := run_inverse (b.code x) (b.start,(b.gate x).symm z)
  rw [b.correct, Equiv.apply_symm_apply] at h
  exact h

end Block

def atSlot (i : Fin q) : Port (Tape M R q) (Option (M × R)) where
  get z := z i
  put z a j := if j = i then a else z j
  get_put _ _ := by simp
  put_get z := by funext j; by_cases h : j = i <;> simp [h]
  put_put z a b := by funext j; by_cases h : j = i <;> simp [h]

def atRaw : Port (Buffer M R q) (Tape M R q) where
  get z := z.raw
  put z a := {z with raw := a}
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def atChanged : Port (Buffer M R q) (Tape M R q) where
  get z := z.changed
  put z a := {z with changed := a}
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def atFound : Port (Buffer M R q) (Option R) where
  get z := z.found
  put z a := {z with found := a}
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def slot (i : Fin q) (s : Mux .slot) (p : Compare M R) (u : X → Input M R)
    (h : s.updateCost ≤ 63) : Block X (Tape M R q) :=
  let b : Block X (Option (M × R)) := {
    Work := s.Work M R
    start := s.start M R
    code x := s.update p (u x)
    gate x := toggle (s.eval p (u x))
    cost := s.updateCost
    length x := Mux.update_length ..
    correct x z := update_slot p (u x) s z
    bound := h }
  b.frame (atSlot i) (fun x => slotGate i (s.eval p (u x))) (by
    intro x z
    funext j
    by_cases hj : j = i <;> simp [b,atSlot,slotGate,hj])

def coin [DecidableEq M] (x : M) (a : Option (M × R)) (old : X → Option R) :
    Block X (Option R) where
  Work := readMux.Work M R
  start := readMux.start M R
  code z := readMux.update (equal M R) {key := some x, incoming := a, oldCoin := old z}
  gate z := toggle (compiledRead x a (old z))
  cost := readMux.updateCost
  length _ := Mux.update_length ..
  correct _ _ := update_coin ..
  bound := by decide

def candidate [DecidableEq C] (E : M → R → C) (c : C) (a : Option (M × R)) :
    Block (Option M) (Option M) where
  Work := matchMux.Work M R
  start := matchMux.start M R
  code z := matchMux.update (matching E c) {incoming := a, oldMsg := z}
  gate z := toggle (compiledMatch E c a z)
  cost := matchMux.updateCost
  length _ := Mux.update_length ..
  correct _ _ := update_msg ..
  bound := by decide

def masked [DecidableEq C] (c0 c : C) : Block (Option M) (Option M) where
  Work := Bool × Option M
  start := (false,none)
  code := protect c0 c
  gate z := toggle (if c = c0 then none else z)
  cost := 5
  length _ := protect_length ..
  correct _ _ := protect_correct ..
  bound := by decide

/-- Blocks indexed by the fields being initialized or extended. -/
def startBlocks (q : ℕ) (x : M) (v : Option R) : List (Block Unit (Buffer M R q)) :=
  (List.finRange q).map (fun i => Block.single (fun _ => onRaw (slotGate i none))) ++
  (List.finRange q).map (fun i =>
    let b := slot i initMux (M:=M) (R:=R) {}
      (fun _ : Unit => {key := some x, value := v, zero := decide (i.val = 0)}) (by decide)
    b.frame atChanged (fun z => onChanged (b.gate z)) (fun _ _ => rfl)) ++
  [Block.single (fun _ => onFound (toggle none))]

def advance [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) :
    List (Block (Buffer M R q) (Buffer M R q)) :=
  let w := fun (i : Fin q) (u : Buffer M R q) =>
    wires x v a i (u.raw i) (back u.raw i 1) (back u.raw i 2)
      (u.changed i) (back u.changed i 1)
  let f := coin x a (fun u : Buffer M R q => u.found)
  (List.finRange q).map (fun i =>
    let b := slot i rawMux {} (w i) (by decide)
    b.frame atRaw (fun z => onRaw (b.gate z)) (fun _ _ => rfl)) ++
  (List.finRange q).map (fun i =>
    let b := slot i stepMux (ordered M R) (w i) (by decide)
    b.frame atChanged (fun z => onChanged (b.gate z)) (fun _ _ => rfl)) ++
  [f.frame atFound (fun z => onFound (f.gate z)) (fun _ _ => rfl)]

def emitBox (M R : Type) (q : ℕ) : List (Block (Buffer M R q) (Box M R q)) :=
  (boxGates (fun u : Buffer M R q => (u.changed,u.found))).map Block.single

def project (l : List (Block X S)) := l.map Block.gate

lemma startBlocks_project (q : ℕ) (x : M) (v : Option R) :
    project (startBlocks q x v) = bufferGates (fun _ : Unit => compiledInit q x v) := by
  simp only [startBlocks, project, bufferGates, tapeGates, List.map_append, List.map_map,
    List.map_cons, List.map_nil, Function.comp_def]
  rfl

lemma advance_project [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) :
    project (advance (q:=q) x v a) = bufferGates (compiledStep x v a) := by
  simp only [advance, project, bufferGates, tapeGates, List.map_append, List.map_map,
    List.map_cons, List.map_nil, Function.comp_def]
  rfl

lemma emitBox_project (M R : Type) (q : ℕ) :
    project (emitBox M R q) = boxGates (fun u : Buffer M R q => (u.changed,u.found)) := by
  simp only [emitBox, project, List.map_map]
  exact List.map_id _

def cost (l : List (Block X S)) : ℕ := (l.map Block.cost).sum

lemma cost_bound (l : List (Block X S)) : cost l ≤ 63 * (project l).length := by
  induction l with
  | nil => simp [cost,project]
  | cons b l ih =>
    simp only [project, List.length_map] at ih ⊢
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
    have := b.bound
    omega

lemma startBlocks_cost (q : ℕ) (x : M) (v : Option R) :
    cost (startBlocks q x v) = q + q * initMux.updateCost + 1 := by
  simp [cost, startBlocks, Block.single, Block.frame, slot, Function.comp_def,Nat.add_assoc]

lemma advance_cost [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) :
    cost (advance (q:=q) x v a) =
      q * rawMux.updateCost + q * stepMux.updateCost + readMux.updateCost := by
  simp [cost, advance, Block.frame, slot, coin, Function.comp_def,Nat.add_assoc]

lemma emitBox_cost (M R : Type) (q : ℕ) : cost (emitBox M R q) = q+1 := by
  simp [cost, emitBox, Block.single, Function.comp_def]


/-- Syntax of one pass with per-block reversible implementations. -/
structure Plan (X S A : Type) where
  base : List (Block Unit S)
  next : X → List (Block S S)
  out : List (Block S A)

def Plan.circuit (p : Plan X S A) (t : Fin q → X) : Gates (History S q × A) :=
  scan ((project p.base).map (· ())) (fun x => project (p.next x)) (project p.out) t

/-- Count both the forward pass and the reverse pass. -/
def Plan.gates (p : Plan X S A) (t : Fin q → X) : ℕ :=
  2 * (cost p.base + ((List.ofFn t).map (fun x => cost (p.next x))).sum) + cost p.out

lemma Plan.gates_le (p : Plan X S A) (t : Fin q → X) (k : ℕ)
    (h : ∀ x, (project (p.next x)).length = k) :
    p.gates t ≤ 63 * (p.circuit t).length := by
  have hh (l : List X) : (l.map (fun x => cost (p.next x))).sum ≤ 63 * (l.length * k) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hn := cost_bound (p.next x)
      rw [h] at hn
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length,Nat.mul_add]
      omega
  have hv := hh (List.ofFn t)
  rw [List.length_ofFn] at hv
  rw [Plan.gates, Plan.circuit,scan_length _ _ _ _ k h,List.length_map]
  have := cost_bound p.base
  have := cost_bound p.out
  omega

def swapPlan [LinearOrder M] (q : ℕ) (x : M) (v : Option R) :
    Plan (Option (M × R)) (Buffer M R q) (Box M R q) where
  base := startBlocks q x v
  next := advance x v
  out := emitBox M R q

def readPlan [DecidableEq M] (x : M) :
    Plan (Option (M × R)) (Option R) (Option R) where
  base := [Block.single (fun _ => Equiv.refl _)]
  next a := [coin x a id]
  out := [Block.single toggle]

def routePlan [DecidableEq C] (E : M → R → C) (c0 c : C) :
    Plan (Option (M × R)) (Option M) (Option M) where
  base := [Block.single (fun _ => Equiv.refl _)]
  next a := [candidate E c a]
  out := [masked c0 c]

theorem swapPlan_eq [LinearOrder M] (x : M) (b : Box M R q) :
    (swapPlan q x b.2).circuit b.1 = swapScan x b := by
  simp only [swapPlan, Plan.circuit, startBlocks_project, advance_project, emitBox_project, swapScan]

theorem readPlan_eq [DecidableEq M] (x : M) (t : Tape M R q) :
    (readPlan x).circuit t = readScan x t := rfl

theorem routePlan_eq [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    (routePlan E c0 c).circuit t = routeScan E c0 c t := rfl

theorem swapPlan_gates [LinearOrder M] (x : M) (b : Box M R q) :
    (swapPlan q x b.2).gates b.1 =
      2 * ((q + q*9 + 1) + q*(q*15 + q*63 + 9)) + (q+1) := by
  simp [Plan.gates, swapPlan, startBlocks_cost, advance_cost, emitBox_cost, Mux.updateCost,-List.map_ofFn]

theorem readPlan_gates [DecidableEq M] (x : M) (t : Tape M R q) :
    (readPlan x).gates t = 2*(1+q*9)+1 := by
  simp [Plan.gates, readPlan, cost, coin, Block.single, Mux.updateCost,-List.map_ofFn]

theorem routePlan_gates [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    (routePlan E c0 c).gates t = 2*(1+q*9)+5 := by
  simp [Plan.gates, routePlan, cost, candidate, masked, Block.single, Mux.updateCost,-List.map_ofFn]

theorem swapPlan_le [LinearOrder M] (x : M) (b : Box M R q) :
    (swapPlan q x b.2).gates b.1 ≤ 63 * (swapScan x b).length := by
  rw [← swapPlan_eq]
  exact Plan.gates_le _ _ (2*q+1) (by simp [swapPlan, advance_project])

theorem readPlan_le [DecidableEq M] (x : M) (t : Tape M R q) :
    (readPlan x).gates t ≤ 63 * (readScan x t).length := by
  rw [← readPlan_eq]
  exact Plan.gates_le _ _ 1 (fun _ => rfl)

theorem routePlan_le [DecidableEq C] (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    (routePlan E c0 c).gates t ≤ 63 * (routeScan E c0 c t).length := by
  rw [← routePlan_eq]
  exact Plan.gates_le _ _ 1 (fun _ => rfl)

/-- Semantics from the executable block alone, running its reverse code
for the inverse. Both projections drop only restored private registers. -/
def Block.execute (b : Block X S) (x : X) : Equiv.Perm S where
  toFun z := (run (b.code x) (b.start,z)).2
  invFun z := (run ((b.code x).reverse.map Equiv.symm) (b.start,z)).2
  left_inv z := by dsimp only; rw [b.correct,b.inverse_correct]; simp
  right_inv z := by dsimp only; rw [b.inverse_correct,b.correct]; simp

theorem Block.execute_eq (b : Block X S) : b.execute = b.gate := by
  funext x
  apply Equiv.ext
  intro z
  change (run (b.code x) (b.start,z)).2 = _
  rw [b.correct]

/-- Each scan invocation computes its writes by running real block code
with a fresh local workspace. The inverse order is fixed by Rev.scan. -/
def Plan.expanded (p : Plan X S A) (t : Fin q → X) : Gates (History S q × A) :=
  scan (p.base.map (fun b => b.execute ())) (fun x => (p.next x).map Block.execute)
    (p.out.map Block.execute) t

theorem Plan.expanded_eq (p : Plan X S A) (t : Fin q → X) :
    p.expanded t = p.circuit t := by
  have h : (Block.execute (X:=S) (S:=S)) = Block.gate := funext Block.execute_eq
  have h' : (Block.execute (X:=S) (S:=A)) = Block.gate := funext Block.execute_eq
  simp only [Plan.expanded, Plan.circuit, project, List.map_map, Function.comp_def,
    Block.execute_eq,h,h']

theorem expanded_swap [LinearOrder M] (x : M) (b z : Box M R q) :
    run ((swapPlan q x b.2).expanded b.1) (fun _ => zeroBuffer M R q,z) =
      (fun _ => zeroBuffer M R q,mix (swapFn x b) z) := by
  rw [Plan.expanded_eq, swapPlan_eq, swapScan_correct]

theorem expanded_read [DecidableEq M] (x : M) (t : Tape M R q) (z : Option R) :
    run ((readPlan x).expanded t) (fun _ => none,z) =
      (fun _ => none,toggle (findKey x (unpack t)) z) := by
  rw [Plan.expanded_eq, readPlan_eq, readScan_correct]

theorem expanded_route [DecidableEq C] (E : M → R → C) (c0 c : C)
    (t : Tape M R q) (z : Option M) :
    run ((routePlan E c0 c).expanded t) (fun _ => none,z) =
      (fun _ => none,toggle (route E c0 c t) z) := by
  rw [Plan.expanded_eq, routePlan_eq, routeScan_correct]

end FO.Poly.Update

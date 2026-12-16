import FO.Stream

/-!
# Local circuits for the suffix scan

A circuit is a fixed tree of word multiplexers. Its inputs are the incoming
slot, the address and coin, five local suffix slots, one scalar accumulator,
and two hardwired position flags. There is no operation that takes a tape,
an arbitrary function on a buffer, or a data-dependent array index.
We count both branches even when a control bit is known at initialization.
-/
namespace FO.Poly.Word

variable {M R C : Type} {q : ℕ}

inductive Kind where
  | slot | coin | msg

abbrev Payload (M R : Type) : Kind → Type
  | .slot => Option (M × R)
  | .coin => Option R
  | .msg => Option M

structure Input (M R : Type) where
  key : Option M := none
  value : Option R := none
  incoming : Option (M × R) := none
  cur : Option (M × R) := none
  prev : Option (M × R) := none
  prev2 : Option (M × R) := none
  oldChanged : Option (M × R) := none
  oldPrevChanged : Option (M × R) := none
  oldCoin : Option R := none
  oldMsg : Option M := none
  zero : Bool := false
  one : Bool := false

/-- Leaves only select, project, or pair words, preserving their presence flags. -/
inductive Source : Kind → Type where
  | incoming : Source .slot
  | cur : Source .slot
  | prev : Source .slot
  | prev2 : Source .slot
  | oldChanged : Source .slot
  | oldPrevChanged : Source .slot
  | write : Source .slot
  | blank : Source .slot
  | label : Source .coin
  | oldCoin : Source .coin
  | candidate : Source .msg
  | oldMsg : Source .msg

variable {k : Kind}

def Source.eval (u : Input M R) : Source k → Payload M R k
  | .incoming => u.incoming
  | .cur => u.cur
  | .prev => u.prev
  | .prev2 => u.prev2
  | .oldChanged => u.oldChanged
  | .oldPrevChanged => u.oldPrevChanged
  | .write => u.key.bind fun x => u.value.map (x,·)
  | .blank => none
  | .label => u.incoming.map Prod.snd
  | .oldCoin => u.oldCoin
  | .candidate => u.incoming.map Prod.fst
  | .oldMsg => u.oldMsg

inductive Test where
  | present | hasValue | eq | lt | zero | one | encrypt
  deriving DecidableEq

/-- The comparator interfaces are instantiated below only with address
equality, address order, and an encryption followed by ciphertext equality.
Unused comparators are tied low. -/
structure Compare (M R : Type) where
  eq : M → M → Bool := fun _ _ => false
  lt : M → M → Bool := fun _ _ => false
  encrypt : M → R → Bool := fun _ _ => false

def Test.eval (p : Compare M R) (u : Input M R) : Test → Bool
  | .present => u.incoming.isSome
  | .hasValue => u.value.isSome
  | .eq => u.key.any fun x => u.incoming.any fun z => p.eq x z.1
  | .lt => u.key.any fun x => u.incoming.any fun z => p.lt x z.1
  | .zero => u.zero
  | .one => u.one
  | .encrypt => u.incoming.any fun z => p.encrypt z.1 z.2

inductive Mux (k : Kind) where
  | leaf (s : Source k)
  | mux (test : Test) (yes no : Mux k)

def Mux.eval (p : Compare M R) (u : Input M R) : Mux k → Payload M R k
  | .leaf s => s.eval u
  | .mux t a b => if t.eval p u then a.eval p u else b.eval p u

/-- One leaf, or one test plus a selector and both subtrees. -/
def Mux.cost : Mux k → ℕ
  | .leaf _ => 1
  | .mux _ a b => 2 + a.cost + b.cost

def Mux.encCalls : Mux k → ℕ
  | .leaf _ => 0
  | .mux t a b => (if t = .encrypt then 1 else 0) + a.encCalls + b.encCalls

/-- Compute the expression, perform one controlled output update and undo it
by running the computation in reverse. The controlled update remains in place. -/
def Mux.updateCost (s : Mux k) : ℕ := 2 * s.cost + 1

open Mux

def stepMux : Mux .slot :=
  mux .present
    (mux .lt
      (mux .hasValue
        (mux .zero (leaf .write) (mux .one (leaf .incoming) (leaf .prev2)))
        (mux .zero (leaf .incoming) (leaf .prev)))
      (mux .eq
        (mux .hasValue (mux .zero (leaf .write) (leaf .prev)) (leaf .cur))
        (mux .zero (leaf .incoming) (leaf .oldPrevChanged))))
    (leaf .oldChanged)

def rawMux : Mux .slot :=
  mux .present (mux .zero (leaf .incoming) (leaf .prev)) (leaf .cur)

def initMux : Mux .slot := mux .zero (leaf .write) (leaf .blank)
def readMux : Mux .coin := mux .eq (leaf .label) (leaf .oldCoin)
def matchMux : Mux .msg := mux .encrypt (leaf .candidate) (leaf .oldMsg)

@[simp] theorem step_cost : stepMux.cost = 31 := by decide
@[simp] theorem raw_cost : rawMux.cost = 7 := by decide
@[simp] theorem init_cost : initMux.cost = 4 := by decide
@[simp] theorem read_cost : readMux.cost = 4 := by decide
@[simp] theorem match_cost : matchMux.cost = 4 := by decide

theorem enc_calls : stepMux.encCalls = 0 ∧ rawMux.encCalls = 0 ∧ initMux.encCalls = 0 ∧
    readMux.encCalls = 0 ∧ matchMux.encCalls = 1 := by decide

theorem update_bound : stepMux.updateCost ≤ 63 ∧ rawMux.updateCost ≤ 63 ∧
    initMux.updateCost ≤ 63 ∧ readMux.updateCost ≤ 63 ∧ matchMux.updateCost ≤ 63 := by decide

def ordered (M R : Type) [LinearOrder M] : Compare M R where
  eq := fun x y => decide (x = y)
  lt := fun x y => decide (x < y)

def equal (M R : Type) [DecidableEq M] : Compare M R where
  eq := fun x y => decide (x = y)

def matching [DecidableEq C] (E : M → R → C) (c : C) : Compare M R where
  encrypt := fun x r => decide (E x r = c)

def wires (x : M) (v : Option R) (a : Option (M × R)) (i : Fin q)
    (cur prev prev2 oldChanged oldPrevChanged : Option (M × R)) : Input M R where
  key := some x
  value := v
  incoming := a
  cur := cur
  prev := prev
  prev2 := prev2
  oldChanged := oldChanged
  oldPrevChanged := oldPrevChanged
  zero := decide (i.val = 0)
  one := decide (i.val = 1)

theorem stepMux_eq [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R)) (i : Fin q)
    (cur prev prev2 oldChanged oldPrevChanged : Option (M × R)) :
    stepMux.eval (ordered M R) (wires x v a i cur prev prev2 oldChanged oldPrevChanged) =
    stepAt x v a i cur prev prev2 oldChanged oldPrevChanged := by
  cases a <;> cases v <;>
    simp [stepMux, Mux.eval, Source.eval, Test.eval, ordered, wires, stepAt]

theorem rawMux_eq (x : M) (v : Option R) (a : Option (M × R)) (i : Fin q)
    (cur prev prev2 oldChanged oldPrevChanged : Option (M × R)) :
    rawMux.eval {} (wires x v a i cur prev prev2 oldChanged oldPrevChanged) =
    rawAt a i cur prev := by
  cases a <;> simp [rawMux, Mux.eval, Source.eval, Test.eval, wires, rawAt]

def compiledRead [DecidableEq M] (x : M) (a : Option (M × R)) (s : Option R) : Option R :=
  readMux.eval (equal M R) { key := some x, incoming := a, oldCoin := s }

def compiledMatch [DecidableEq C] (E : M → R → C) (c : C) (a : Option (M × R))
    (s : Option M) : Option M :=
  matchMux.eval (matching E c) { incoming := a, oldMsg := s }

theorem compiledRead_eq [DecidableEq M] (x : M) (a : Option (M × R)) (s : Option R) :
    compiledRead x a s = readStep x a s := by
  cases a <;> simp [compiledRead, readMux, Mux.eval, Source.eval, Test.eval, equal, readStep]

theorem compiledMatch_eq [DecidableEq C] (E : M → R → C) (c : C) (a : Option (M × R))
    (s : Option M) : compiledMatch E c a s = matchStep E c a s := by
  cases a <;> simp [compiledMatch, matchMux, Mux.eval, Source.eval, Test.eval, matching, matchStep]

def compiledInit (q : ℕ) (x : M) (v : Option R) : Buffer M R q where
  raw := fun _ => none
  changed := fun i => initMux.eval (M:=M) (R:=R) {}
    { key := some x, value := v, zero := decide (i.val = 0) }
  found := none

theorem compiledInit_eq (q : ℕ) (x : M) (v : Option R) :
    compiledInit q x v = init q x v := by
  simp [compiledInit, init, initMux, Mux.eval, Source.eval, Test.eval]

def compiledStep [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R))
    (u : Buffer M R q) : Buffer M R q :=
  let w := fun i => wires x v a i (u.raw i) (back u.raw i 1) (back u.raw i 2)
    (u.changed i) (back u.changed i 1)
  ⟨fun i => rawMux.eval {} (w i), fun i => stepMux.eval (ordered M R) (w i),
   compiledRead x a u.found⟩

theorem compiledStep_eq [LinearOrder M] (x : M) (v : Option R) (a : Option (M × R))
    (u : Buffer M R q) : compiledStep x v a u = step x v a u := by
  simp only [compiledStep, rawMux_eq, stepMux_eq, compiledRead_eq, step]

end FO.Poly.Word

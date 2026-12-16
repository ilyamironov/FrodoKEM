import FO.Machine

/-!
# Online compilation with classical control

The source supplies one response to a request for its current control state.
The compiler translates this response into a bounded list of pulses or a
measurement. The source's successors remain opaque. After observing a bit
the driver retains only the selected state. The trees below describe the
semantics of this interaction up to a given number of source steps.
-/
noncomputable section
namespace FO.Poly

inductive Node (T W U : Type) where
  | stop
  | step (t : T) (u : U)
  | branch (p : W → Prop) (yes no : U)

variable {T W U J M C : Type} {ℓ n : ℕ}

/-- A measurement supplies its outcome. Other responses ignore that bit. -/
def Node.next (outcome : Bool) : Node T W U → Option U
  | .stop => none
  | .step _ u => some u
  | .branch _ yes no => some (if outcome then yes else no)

def Node.batch : Node (List T) W U → List T
  | .step ts _ => ts
  | _ => []

/-- A bounded semantic unfolding. No finiteness assumption on the state space. -/
def unroll (δ : U → Node T W U) : ℕ → U → Tree T W
  | 0, _ => .stop
  | fuel + 1, u =>
    match δ u with
    | .stop => .stop
    | .step t v => .step t (unroll δ fuel v)
    | .branch p a b => .branch p (unroll δ fuel a) (unroll δ fuel b)

theorem depth_unroll (δ : U → Node T W U) (fuel : ℕ) (u : U) :
    depth (unroll δ fuel u) ≤ fuel := by
  induction fuel generalizing u with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold depth at *
    rw [unroll]
    cases δ u with
    | stop => exact Nat.zero_le _
    | step t v => simp only [duration]; have := ih v; omega
    | branch p a b => simp only [duration]; have := ih a; have := ih b; omega

/-- Expose the first instruction or measurement without descending into the tree. -/
def expose : Tree T W → Node T W (Tree T W)
  | .stop => .stop
  | .step t s => .step t s
  | .branch p a b => .branch p a b

theorem unroll_expose (s : Tree T W) {fuel : ℕ} (h : depth s ≤ fuel) :
    unroll expose fuel s = s := by
  induction s generalizing fuel with
  | stop => cases fuel <;> rfl
  | step t s ih =>
    simp only [depth, duration] at h
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hs : depth s ≤ fuel := by unfold depth; omega
      simp only [unroll, expose, ih hs]
  | branch p a b ha hb =>
    simp only [depth, duration] at h
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ha' : depth a ≤ fuel := by unfold depth; omega
      have hb' : depth b ≤ fuel := by unfold depth; omega
      simp only [unroll, expose, ha ha', hb hb']

private lemma bind_prefix (L : T → List J) (ts : List T) (s : Tree T W) :
    (ts.foldr Tree.step s).bindGates L =
      (ts.flatMap L).foldr Tree.step (s.bindGates L) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, Tree.bindGates, ih, List.flatMap_cons, List.foldr_append]

variable [Fintype W]

/-- The only four gate cases come from the source language. -/
def online_emit (t : CGate M (Bits ℓ) C (Bits n) W) :
    List (Pulse M C (W × Bool) ℓ n) :=
  (emit (realGate t)).flatMap expand

theorem online_emit_length (t : CGate M (Bits ℓ) C (Bits n) W) :
    (online_emit t).length =
      match t with
      | .localOp _ _ => 1
      | .coins _ => 17
      | .hash _ => 3
      | .decap _ => 9 := by
  cases t <;> rfl

theorem online_emit_bound (t : CGate M (Bits ℓ) C (Bits n) W) :
    (online_emit t).length ≤ 17 := by
  rw [online_emit_length]
  cases t <;> simp

/-- Translate a single response. Neither successor is evaluated here. -/
def online (δ : U → Node (CGate M (Bits ℓ) C (Bits n) W) W U) (u : U) :
    Node (List (Pulse M C (W × Bool) ℓ n)) (W × Bool) U :=
  match δ u with
  | .stop => .stop
  | .step t v => .step (online_emit t) v
  | .branch p a b => .branch (fun z => p z.1) a b

theorem online_batch_bound (δ : U → Node (CGate M (Bits ℓ) C (Bits n) W) W U) (u : U) :
    (online δ u).batch.length ≤ 17 := by
  unfold online
  cases δ u with
  | step t v => exact online_emit_bound t
  | stop | branch => exact Nat.zero_le _

theorem online_next (δ : U → Node (CGate M (Bits ℓ) C (Bits n) W) W U)
    (u : U) (outcome : Bool) :
    (online δ u).next outcome = (δ u).next outcome := by
  unfold online
  cases δ u <;> rfl

theorem online_correct (δ : U → Node (CGate M (Bits ℓ) C (Bits n) W) W U)
    (fuel : ℕ) (u : U) :
    (unroll (online δ) fuel u).bindGates id =
      ((realTree (unroll δ fuel u)).bindGates emit).bindGates expand := by
  induction fuel generalizing u with
  | zero => rfl
  | succ fuel ih =>
    rw [unroll, unroll, online]
    cases δ u with
    | stop => rfl
    | step t v =>
      simp only [Tree.bindGates, realTree, bind_prefix, id_eq, ih, online_emit]
    | branch p a b =>
      simp only [Tree.bindGates, realTree, ih]

theorem online_tree (s : Tree (CGate M (Bits ℓ) C (Bits n) W) W) {fuel : ℕ}
    (h : depth s ≤ fuel) :
    (unroll (online expose) fuel s).bindGates id =
      ((realTree s).bindGates emit).bindGates expand := by
  rw [online_correct, unroll_expose s h]

end FO.Poly

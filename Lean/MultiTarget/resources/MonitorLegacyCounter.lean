import ReaderGuardStack
import SlimFetchStates
import Mathlib.Tactic.GCongr

/-! Size of the transition-restricted source-length scan. The scan sums
one presence bit per source clock tick. Count both copies of the loop
body in the control table and the live accumulator in the running time. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen Box
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LengthMeter
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ}
    {f g : ∀ n, X n → List ℕ → ℕ} {γ : Type} [Fintype γ]
    {v : ∀ n, X n → List ℕ → Option γ}

/-- Constant table of the counter loop, with a one-state dummy body. -/
def frameStates (d : ℕ) :=
  (Box.add (α:=Bool) 1 false).states + (Box.add (α:=Bool) (d+2) false).states +
    (loop (Counter.sumStep d (done (α:=Bool) ())) ()).states

theorem sum_states (a : Counter input d f) (b : Counter input (d+2) g) :
    ((a.sum b).program (α:=Bool)).states + 2 =
      (a.program (α:=Bool)).states + frameStates d + 2*(b.program (α:=Bool)).states := by
  simp only [Counter.sum,frameStates,states_loop,Fintype.sum_unique,Counter.sumStep,states_bind]
  simp only [Fintype.sum_option,Fintype.sum_bool,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_false,ite_true,states_bind,Fintype.sum_unique,states_done]
  omega

def markStates := (Box.add (α:=Bool) 0 false).states + (many (α:=Bool) 0 1).states

theorem presence_states (r : Read input d v) :
    ((r.counter Layers.present).program (α:=Bool)).states ≤
      (r.program (α:=Bool)).states + Fintype.card (Option γ)*markStates := by
  simp only [Read.counter,Read.branchCounter,Counter.const,states_bind,Fintype.sum_unique]
  apply Nat.add_le_add_left
  apply sum_le
  intro y
  cases y with
  | none =>
    change (Box.add (α:=Bool) 0 false).states + (many (α:=Bool) 0 0).states ≤
      (Box.add (α:=Bool) 0 false).states + (many (α:=Bool) 0 1).states
    rw [many,many,states_seq,many]
    omega
  | some _ => exact le_rfl

def table (d bound users pk source : ℕ) :=
  sizeCap bound 1 + frameStates d +
    2*(Read.fetchStates users pk source (9*source) (duplicate (α:=Bool) 1).states +
      (9*source+1)*markStates)

theorem table_bound (a : Counter input d f) (r : Read input (d+2) v)
    {bound users pk source : ℕ} (ha : (a.program (α:=Bool)).states ≤ sizeCap bound 1)
    (hr : (r.program (α:=Bool)).states ≤
      Read.fetchStates users pk source (9*source) (duplicate (α:=Bool) 1).states)
    (hc : Fintype.card (Option γ) ≤ 9*source+1) :
    ((a.sum (r.counter Layers.present)).program (α:=Bool)).states ≤
      table d bound users pk source := by
  have hp := (presence_states r).trans (Nat.add_le_add hr (Nat.mul_le_mul_right _ hc))
  apply (Nat.le_add_right _ 2).trans
  rw [sum_states]
  exact Nat.add_le_add (Nat.add_le_add_right ha _) (Nat.mul_le_mul_left _ hp)

theorem table_poly (d : ℕ) {B U P S : ℕ → ℕ}
    (hb : Poly B) (hu : Poly U) (hp : Poly P) (hs : Poly S) :
    Poly (fun i => table d (B i) (U i) (P i) (S i)) := by
  have bound : Poly (fun i => sizeCap (B i) 1) :=
    (Poly.const _).add ((Poly.const 3).mul
      ((((hb.add (Poly.const 1)).mul (Poly.const 9)).mul (Poly.const _)).add (Poly.const _)))
  have branches := (((Poly.const 9).mul hs).add (Poly.const 1)).mul (Poly.const markStates)
  exact (bound.add (Poly.const _)).add ((Poly.const 2).mul
    ((Read.slimStates_poly hu hp hs (Poly.const _)).add branches))

def markTime (R : ℕ) := 10*(R+1)+(1*(100*(R+1+1))+1)+1

theorem presence_time (r : Read input d v) (n R : ℕ) :
    (r.counter Layers.present).time n R ≤ r.time n R + markTime R := by
  simp only [Read.counter,Read.branchCounter,Counter.const]
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro y _
  cases y with
  | none =>
    simp only [Layers.present,Option.isSome_none,Bool.false_eq_true,ite_false,markTime]
    omega
  | some _ => exact le_rfl

/-- `pk` is the key bit length, `k` is the users generator clock,
`u` is the number of users, `t` is the source clock, and `s` counts
source states. `R` bounds the stack on entry. -/
def replayTime (pk n k u t s R j : ℕ) :=
  2000000 * (readSize pk n k u t R j (9*s))^3

def lookup (pk n k u t s R : ℕ) :=
  replayTime pk n k u t s R (duplicateCost (R+1)+R)

def term (pk n k u t s R : ℕ) := lookup pk n k u t s R + markTime R

theorem term_mono {pk n k u t s R R' : ℕ} (h : R ≤ R') :
    term pk n k u t s R ≤ term pk n k u t s R' := by
  unfold term lookup replayTime
  unfold readSize reserve duplicateCost regCost markTime
  gcongr

def clock (n b t R : ℕ) := countCost n b (reserve 1 n b t 0 R) + 1*t

def time (d pk n b k u t s R : ℕ) :=
  let K := clock n b t R
  let B := Script.loopSize K R
  let L := K * term pk n k u t s B
  let M := Counter.sumSize d B L
  Counter.sumCost K L M (term pk n k u t s M)

theorem time_bound (a : Counter input d f) (r : Read input (d+2) v)
    {pk n b k u t s R : ℕ} (ha : a.time n R = clock n b t R)
    (hr : ∀ Z, r.time n Z ≤ lookup pk n k u t s Z) :
    (a.sum (r.counter Layers.present)).time n R ≤ time d pk n b k u t s R := by
  let K := clock n b t R
  let B := Script.loopSize K R
  let body := r.counter Layers.present
  have price (Z) : body.time n Z ≤ term pk n k u t s Z :=
    (presence_time r n Z).trans (Nat.add_le_add_right (hr Z) _)
  have L := Nat.mul_le_mul_left K (price B)
  have M := Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 L) (B+d+2)) 1
  have bodyLe := (price _).trans (term_mono M)
  simp only [Counter.sum,ha,time]
  unfold Counter.sumCost Counter.sumOverhead regCost
  gcongr <;> assumption

section Growth
variable {D P N B K U T S R : ℕ → ℕ}

theorem replay_poly {J : ℕ → ℕ} (hp : Poly P) (hn : Poly N) (hk : Poly K) (hu : Poly U)
    (ht : Poly T) (hs : Poly S) (hr : Poly R) (hj : Poly J) :
    Poly (fun i => replayTime (P i) (N i) (K i) (U i) (T i) (S i) (R i) (J i)) := by
  have two := Poly.const 2
  have m := ((((((hn.add hr).add (two.mul hk)).add ((two.mul hp).mul hk)).add
    hp).add (Poly.const 7)).add (hp.mul hu)).add (two.mul ht)
  have room := (m.add (two.mul (hj.add ((Poly.const 9).mul hs)))).add (Poly.const 1)
  exact (Poly.const 2000000).mul (room.pow 3)

theorem term_poly (hp : Poly P) (hn : Poly N) (hk : Poly K) (hu : Poly U)
    (ht : Poly T) (hs : Poly S) (hr : Poly R) :
    Poly (fun i => term (P i) (N i) (K i) (U i) (T i) (S i) (R i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have E := (hr.add one).add one
  have j := (((Poly.const 100).mul E).add
    (two.mul (E.mul ((Poly.const 2000).mul E)))).add hr
  have mark := (((Poly.const 10).mul (hr.add one)).add
    ((one.mul ((Poly.const 100).mul E)).add one)).add one
  exact (replay_poly hp hn hk hu ht hs hr j).add mark

theorem clock_poly (hn : Poly N) (hb : Poly B) (ht : Poly T) (hr : Poly R) :
    Poly (fun i => clock (N i) (B i) (T i) (R i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have z := ((((((hn.add hr).add (two.mul hb)).add ((two.mul one).mul hb)).add
    one).add (Poly.const 7)).add (one.mul ht)).add (Poly.const (2*0))
  have e := z.add one
  have v := (Poly.const 5).mul z
  exact ((((Poly.const 30).mul e).add
    ((hn.mul ((Poly.const 1000).mul e)).add ((Poly.const 10000).mul e))).add
    (((hb.mul (stepCost_poly (two.mul z))).add one).add
      ((v.mul ((Poly.const 50).mul (v.add one))).add one))).add (one.mul ht)

theorem time_poly (hd : Poly D) (hp : Poly P) (hn : Poly N) (hb : Poly B)
    (hk : Poly K) (hu : Poly U) (ht : Poly T) (hs : Poly S) (hr : Poly R) :
    Poly (fun i => time (D i) (P i) (N i) (B i) (K i) (U i) (T i) (S i) (R i)) := by
  have K' := clock_poly hn hb ht hr
  have two := Poly.const 2
  have cap := ((two.mul K').add two).add hr
  have L := K'.mul (term_poly hp hn hk hu ht hs cap)
  have M := ((((cap.add hd).add two).add (two.mul L)).add (Poly.const 1))
  exact Counter.sumCost_poly K' L M (term_poly hp hn hk hu ht hs M)

end Growth

/-- The remaining length uses two saturating subtractions. Only the
left operand needs to scan the source. The right operand is the literal
one or the index reader. -/
def subtractTable (d left right : ℕ) :=
  right + ((slide (α:=Bool) d).states +
    (left + (loop (α:=Bool) (drainStep true d) ()).states))

theorem subtract_table (a : Counter input d f) (b : Counter input d g) :
    ((a.sub b).program (α:=Bool)).states =
      subtractTable d (a.program (α:=Bool)).states (b.program (α:=Bool)).states := by
  simp only [Counter.sub,Counter.merge,states_seq,subtractTable]

def subtractTime (d R : ℕ) (left right : ℕ → ℕ) :=
  let t := right R
  let K := Counter.parked d R t
  let u := left K
  Counter.pairCost t u (K+u)

theorem subtract_time (a : Counter input d f) (b : Counter input d g) (n R : ℕ)
    {l : ℕ → ℕ} (h : ∀ Z, a.time n Z ≤ l Z) :
    (a.sub b).time n R ≤ subtractTime d R l (b.time n) := by
  change subtractTime d R (a.time n) (b.time n) ≤ _
  unfold subtractTime
  dsimp only
  unfold Counter.pairCost slideCost regCost
  gcongr <;> apply h

private def dummy (_ : ℕ) (_ : Unit) : Bits := []
def one (d : ℕ) := Counter.const (input:=dummy) (d:=d+2) 1
def index (d : ℕ) := Layers.opcodeIndex (input:=dummy) (d:=d)

def suffixTable (d count : ℕ) :=
  subtractTable (d+2) (subtractTable (d+2) count ((one d).program (α:=Bool)).states)
    ((index d).program (α:=Bool)).states

def suffixTime (d R : ℕ) (count : ℕ → ℕ) :=
  subtractTime (d+2) R
    (fun Z => subtractTime (d+2) Z count ((one d).time 0)) ((index d).time 0)

theorem suffix_table (a : Counter input (d+2) f) {b : ℕ}
    (h : (a.program (α:=Bool)).states ≤ b) :
    (((a.sub (Counter.const 1)).sub Layers.opcodeIndex).program (α:=Bool)).states ≤
      suffixTable d b := by
  rw [subtract_table,subtract_table]
  change suffixTable d (a.program (α:=Bool)).states ≤ _
  unfold suffixTable subtractTable
  gcongr

theorem suffix_time (a : Counter input (d+2) f) (n R : ℕ)
    {c : ℕ → ℕ} (h : ∀ Z, a.time n Z ≤ c Z) :
    ((a.sub (Counter.const 1)).sub Layers.opcodeIndex).time n R ≤ suffixTime d R c :=
  subtract_time (a.sub (Counter.const 1)) Layers.opcodeIndex n R
    (l:=fun Z => subtractTime (d+2) Z c ((one d).time 0))
    (fun Z => subtract_time a (Counter.const 1) n Z h)

theorem subtract_poly (d : ℕ) {R : ℕ → ℕ} {l r : ℕ → ℕ → ℕ}
    (hl : ∀ {Z}, Poly Z → Poly (fun i => l i (Z i)))
    (hr : Poly (fun i => r i (R i))) (h : Poly R) :
    Poly (fun i => subtractTime d (R i) (l i) (r i)) := by
  have K := (((h.add (Poly.const d)).add ((Poly.const 2).mul hr)).add (Poly.const 1))
  have u := hl K
  exact Counter.pairCost_poly hr u (K.add u)

theorem suffix_table_poly (d : ℕ) {C : ℕ → ℕ} (hc : Poly C) :
    Poly (fun i => suffixTable d (C i)) :=
  (Poly.const _).add ((Poly.const _).add
    (((Poly.const _).add ((Poly.const _).add (hc.add (Poly.const _)))).add (Poly.const _)))

theorem suffix_time_poly (d : ℕ) {R : ℕ → ℕ} {c : ℕ → ℕ → ℕ}
    (hc : ∀ {Z}, Poly Z → Poly (fun i => c i (Z i))) (h : Poly R) :
    Poly (fun i => suffixTime d (R i) (c i)) :=
  subtract_poly (d+2)
    (l:=fun i Z => subtractTime (d+2) Z (c i) ((one d).time 0))
    (r:=fun _ => (index d).time 0)
    (fun {_} hz => subtract_poly (d+2) (r:=fun _ => (one d).time 0)
      hc ((one d).poly hz) hz) ((index d).poly h) h

end LengthMeter
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming

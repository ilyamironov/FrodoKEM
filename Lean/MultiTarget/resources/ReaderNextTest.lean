import ReaderNextRoute
import ReaderNextTime

/-! The one-hot output has a distinguished hit bit and all the live
clocks. Compare both the instruction number and the clipped record when
testing a hit, and the entire recomputed destination on a move. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u q : ℕ}

def test (x : Arg → ℕ) (b v i r dst code record : ℕ) (absent : Bool) : Order p → Bool
  | .silent => false
  | .send z =>
    decide (dst = 0) && ((decide (code = z.offset.eval x + 1) &&
      decide (record = min (z.place r) b)) ^^ absent)
  | .move a n k =>
    decide (dst = shifted b (if a then stepNum b v else v) (i-n.val) (r+k.val))

def follow (f : Pulse.Output p w u → Bool) (r : ℕ) {b : ℕ} (j : Option (Pulse.Time b)) :
    Pulse.Effect p w u → Bool
  | .inl x => j.isNone && Pulse.hit f r x
  | .inr (A,i,k) => decide (j = some (Pulse.clock b A i (r+k)))

theorem test_eq (s : Source.Cursors p w u) (t : Pulse.Time (4*q))
    (j : Option (Pulse.Time (4*q))) (branch : ℕ) (o : Order p) :
    test (args (w+1) u s.target.val s.left.val s.right.val s.user.val)
      (4*q) (Rank.position t.1) t.2.1.val t.2.2.val (Rank.position j)
      ((Radix.code p w u).number ((chooseAt p w u q branch).map Prod.fst))
      (((chooseAt p w u q branch).map (fun x => x.2.val)).getD 0)
      (predicate p w u q branch none) o =
    follow (predicate p w u q branch) t.2.2.val j (realize s (Pulse.phase t.1) t.2.1.val o) := by
  cases o with
  | silent => simp [test,follow,realize,Pulse.hit,Pulse.emit]
  | send z =>
    rw [test,z.offset_eq s,z.place_eq s,rank_absent,choose_eq]
    rfl
  | move a n k =>
    cases a with
    | true =>
      apply Bool.eq_iff_iff.mpr
      simp only [test,ite_true,pass_step,rank_clock,rank_same,follow,realize,decide_eq_true_eq]
    | false =>
      have e := rank_clock (b:=4*q) (Pulse.phase t.1) (t.2.1.val-n.val) (t.2.2.val+k.val)
      rw [pass_id] at e
      apply Bool.eq_iff_iff.mpr
      simp only [test,Bool.false_eq_true,ite_false,e,rank_same,follow,realize,decide_eq_true_eq]

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {x : ∀ n, X n → List ℕ → Arg → ℕ}
    {b v i r dst code recno : ∀ n, X n → List ℕ → ℕ}
    {absent : ∀ n, X n → List ℕ → Bool}

def readPlace (R : Counter input d r) (z : Symbol p) :
    Counter input d (fun n y l => z.place (r n y l)) := by
  unfold Symbol.place
  cases z.advanceBy with
  | none => exact Counter.const 0
  | some k => exact R.add (Counter.const k)

def readTest (operand : ∀ a, Counter input d (fun n y l => x n y l a))
    (B : Counter input d b) (V : Counter input d v) (I : Counter input d i)
    (R : Counter input d r) (D : Counter input d dst) (G : Counter input d code)
    (K : Counter input d recno) (Z : Read input d absent) (o : Order p) :
    Read input d (fun n y l => test (x n y l) (b n y l) (v n y l) (i n y l) (r n y l)
      (dst n y l) (code n y l) (recno n y l) (absent n y l) o) := by
  cases o with
  | silent => exact Read.const false
  | send z =>
    let target := Read.same D (Counter.const 0)
    let gate := Read.same G ((Offset.read (x:=x) operand z.offset).add (Counter.const 1))
    let slot := Read.same K ((readPlace R z).minimum B)
    exact (target.pair (gate.pair (slot.pair Z))).map
      (fun q => q.1 && ((q.2.1 && q.2.2.1) ^^ q.2.2.2))
  | move a n k =>
    let left := I.sub (Counter.const n.val)
    let next := R.add (Counter.const k.val)
    cases a with
    | false => exact Read.same D (readShifted B V left next)
    | true => exact Read.same D (readShifted B (readStep B V) left next)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next

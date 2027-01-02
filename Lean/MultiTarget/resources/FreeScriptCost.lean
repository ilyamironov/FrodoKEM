import FreeScript
import FreeDetectCost

namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical.HeaderGate
open Coherent.Synth (Hardware dummy)
variable {p : Profile} {R I K : Type} [Fintype R] [Fintype I] [Fintype K]

theorem cascade_weight (f : ℕ → Program p K) (n v x y r : ℕ)
    (h : ∀ i, (f i).weighted v x y = r) :
    (cascade f n).weighted v x y = n*r+y := by
  induction n generalizing f with
  | zero => rw [Nat.zero_mul,Nat.zero_add]; rfl
  | succ n ih =>
    change (f 0).weighted v x y + (cascade (fun i => f (i+1)) n).weighted v x y = _
    rw [h,ih _ (fun i => h _)]
    ring

/-! The same linear accounting argument yields exact query counts and an
upper bound at arbitrary nonnegative prices. -/
private theorem ofFn_compare {I : Type*} (rel : ℕ → ℕ → Prop) (refl : ∀ n, rel n n)
    (add : ∀ {a b c d}, rel a b → rel c d → rel (a+c) (b+d))
    {n : ℕ} (g : Fin n → I) (value : I → ℕ) (r : ℕ)
    (ok : ∀ i, rel (value (g i)) r) :
    rel (((List.ofFn g).map value).sum) (n*r) := by
  induction n with
  | zero => simp only [List.ofFn_zero,List.map_nil,List.sum_nil,Nat.zero_mul]; exact refl 0
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm (n*r)]
    exact add (ok 0) (ih _ fun i => ok i.succ)

/-- One initial pass and four per cell. Each pass contains four times
the public time limit in interpreter ticks, bracketed by a load and
unload for each tick. The final costs include flags and identities. -/
def scriptPrice (q body detector y : ℕ) :=
  (1+8*q)*(4*q*(body+2*y)+y) + (8*q+2)*detector + (4*q+5)*y

private theorem collect (q b d y : ℕ) :
    let r := 4*q*(b+2*y)+y
    y+r + 2*((q+q)*(r+2*d+r) + d) + (2*(q+q)+4)*y = scriptPrice q b d y := by
  dsimp [scriptPrice]
  ring

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
variable {users widths : ℕ → ℕ} (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    (k : ℕ)
    (zero : R)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "P" => Hardware p W U Q k ℓ
local notation "D" => R × FreeDetect.Port p × P
local notation "s" => assemble a j cap z k zero
local notation "det" => FreeDetect.inspect a j cap z k

theorem sweep_weight (f : Program p D) (v x y : ℕ) (A : Pass) :
    (sweep a j cap z k f A).weighted v x y = 4*Q*(f.weighted v x y+2*y)+y := by
  refine cascade_weight _ _ _ _ _ _ ?_
  intro i
  change y+(f.weighted v x y+y) = _
  omega

theorem assemble_compare (f : Program p D) (v x y : ℕ)
    (rel : ℕ → ℕ → Prop) (refl : ∀ n, rel n n)
    (add : ∀ {a b c d}, rel a b → rel c d → rel (a+c) (b+d))
    (r : ℕ) (ok : ∀ idx, rel ((det idx).weighted v x y) r) :
    rel (((s f).compile (Q+Q)).program.weighted v x y)
      (scriptPrice Q (f.weighted v x y) r y) := by
  have twice {a b : ℕ} (h : rel a b) : rel (2*a) (2*b) := by
    rw [two_mul,two_mul]
    exact add h h
  let b := 4*Q*(f.weighted v x y+2*y)+y
  have boot : (s f).boot.weighted v x y = y+b := by
    change y + (sweep a j cap z k f .boot).weighted v x y = _
    rw [sweep_weight]
  have dec : rel ((s f).decide.weighted v x y) r := by
    change rel (((det none).reserve R).weighted v x y) r
    rw [Program.weighted_reserve]
    exact ok _
  have cells : rel (((s f).cells.map (Assembly.Cell.cost v x y)).sum) ((Q+Q)*(b+2*r+b)) := by
    refine ofFn_compare rel refl add (cell a j cap z k f) (Assembly.Cell.cost v x y) _ ?_
    intro i
    change rel ((sweep a j cap z k f (.pre i.val)).weighted v x y +
      2*((det (some i.val)).reserve R).weighted v x y +
      (sweep a j cap z k f (.post i.val)).weighted v x y) _
    rw [sweep_weight,Program.weighted_reserve,sweep_weight]
    exact add (add (refl b) (twice (ok _))) (refl b)
  have length : (s f).cells.length = Q+Q := List.length_ofFn
  rw [Assembly.Script.compile_cost,boot,length,← collect]
  exact add (add (refl _) (twice (add cells dec))) (refl _)

theorem assemble_calls (f : Program p D) :
    ((s f).compile (Q+Q)).program.calls = (1+8*Q)*(4*Q)*f.calls + (8*Q+2)*(2*U+2) := by
  rw [Program.weighted_calls,Program.weighted_calls]
  have eq := assemble_compare a j cap z k zero f 1 0 0 Eq (fun _ => rfl)
    (fun u v => congrArg₂ Nat.add u v) (2*U+2) (fun idx => by
      rw [← Program.weighted_calls,FreeDetect.inspect_calls])
  rw [eq,scriptPrice]
  ring

theorem assemble_queries (f : Program p D) (h : Tape p) :
    (((s f).compile (Q+Q)).program.lower h).queries =
      (1+8*Q)*(4*Q)*(f.lower h).queries := by
  have eq := assemble_compare a j cap z k zero f 0 1 0 Eq (fun _ => rfl)
    (fun u v => congrArg₂ Nat.add u v) 0 (fun idx => by
      rw [← Program.weighted_lower _ h]
      exact FreeDetect.inspect_queries a j cap z k idx h)
  rw [Shared.Circuit.queries,Shared.Circuit.queries,Program.weighted_lower,
    Program.weighted_lower,eq,scriptPrice]
  ring

theorem assemble_limit (f : Program p D) (v x y : ℕ) :
    ((s f).compile (Q+Q)).program.weighted v x y ≤
      scriptPrice Q (f.weighted v x y)
        ((2*U+2)*v + (WideRead.Board.operations p W U cap Q + 5 - (2*U+2))*y) y :=
  assemble_compare a j cap z k zero f v x y (· ≤ ·) (fun _ => Nat.le_refl _)
    Nat.add_le_add _ (fun idx => FreeDetect.inspect_limit a j cap z k idx v x y)

end
end Frodo.Security.SeedOnly.UniformGate.Free

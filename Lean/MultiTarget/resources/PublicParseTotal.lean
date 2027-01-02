import PublicParserPolynomial

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Series
variable {p : Profile}
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]
local notation "Q" => a.uniform.time
local notation "X" => ofFamily a sz
variable (i : ℕ) (z : Packet p (U i) (C i))
open Expr (cap startupWidth selector detector ops costA costC sweep port q)
open SynthReader (tokens charge)
open SynthReader.Selector (row row_length positive)
abbrev Fee (p : Profile) := ∀ w, List (Op p w) → ℕ → ℕ

def decodeWork (p : Profile) : Fee p := fun _ xs g => charge xs g
def decodeMemory (p : Profile) : Fee p := fun w xs g =>
  (tokens xs).length * UniformGate.slot p (w-1) g

/-- Decode each of the distinct framed blocks once. -/
def parseAll (f : Fee p) :=
  let startup := f _ (Wide.setPort p (Startup.span X i)) (Startup.budget X i)
  let step := fun j back => f _ (row (W i) (2*Q i) z (a.code i z.1.keys) (a.uniform.length i z.1.keys) back j)
    ((Expr.tickCap).eval X i)
  let test := fun j =>
    f _ (Prepare.row a sz i z j) (Prepare.budget a sz i) +
      (f _ (@Address.ops X hu i z) (Address.budget X i) +
        f _ (@Decision.ops X hu i z) (Decision.budget X i))
  startup + (∑ j : Selector.Point (Q i), (step j false + step j true)) +
    (∑ j : Fin (SynthReader.Detector.count (Q i)), test j)

private theorem billSum {J : Type} [Fintype J] (f : J → ℕ) {n b : ℕ}
    (cnt : Fintype.card J = n) (h : ∀ j, f j ≤ b) : ∑ j, f j ≤ n*b := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j).trans ?_
  rw [Finset.sum_const,Finset.card_univ,cnt,smul_eq_mul]

theorem parse_bound (f : Fee p) (rate : Expr → Expr → Expr)
    (h : ∀ (n t : Expr) (xs : List (Op p (n.eval X i))),
      0 < n.eval X i → xs.length ≤ t.eval X i →
      f _ xs ((Expr.cap n t).eval X i) ≤ (rate n t).eval X i) :
    parseAll a sz i z f ≤ (Expr.parsers rate).eval X i := by
  let wd := Expr.selector (2*Expr.q)
  let rateTick := (rate wd Expr.sweep).eval X i
  let cost := (rate Expr.detector Expr.ops).eval X i +
    ((rate Expr.detector (78*costA)).eval X i + (rate Expr.detector (78*costC)).eval X i)
  change _ ≤ (rate startupWidth port).eval X i +
    SynthReader.Selector.count (Q i)*(rateTick+rateTick) + SynthReader.Detector.count (Q i)*cost
  have branch (n : ℕ) (b : Expr) (xs : List (Op p n)) (hn : 0 < n)
      (hl : xs.length ≤ b.eval X i) (d : Expr) (e : d.eval X i = n) :
      f _ xs (SynthReader.cap p n (b.eval X i)) ≤ (rate d b).eval X i := by
    subst n
    exact h _ _ xs hn hl
  refine Nat.add_le_add (Nat.add_le_add ?_ (billSum _ (Fintype.card_congr
    (SynthReader.Selector.address (Q i)) |>.trans (Fintype.card_fin _)) ?_))
      (billSum _ (Fintype.card_fin _) ?_)
  · apply branch _ port _ (Nat.succ_pos _) (Wide.prefix_price p (Startup.span X i) 0).1
    change ((portWidth p + Expr.span.eval X i)+(portWidth p + 2))+1 = _
    rw [Expr.span_eq]
    rfl
  · intro j
    exact Nat.add_le_add (h wd Expr.sweep _ (positive ..) (row_length ..))
      (h wd Expr.sweep _ (positive ..) (row_length ..))
  · intro j
    exact Nat.add_le_add
      (branch _ Expr.ops _ (Nat.succ_pos _) (Prepare.length a sz i z j) _ (Expr.detector_eq X i))
      (Nat.add_le_add
        (branch _ (78*costA) _ (Nat.succ_pos _) (@Address.length X hu i z) _ (Expr.detector_eq X i))
        (branch _ (78*costC) _ (Nat.succ_pos _) (@Decision.length X hu i z) _ (Expr.detector_eq X i)))

end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

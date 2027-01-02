import RouteDecode
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Source.Adaptive (readHot)
variable {I : Type} {n : ℕ} [NeZero n]

/-- Reproduce the total decoder on multiple-hot and all-zero inputs too. -/
def pick (f : Fin n → I) (v : Fin n) : Expr I :=
  let earlier := anyOf fun j => both (.bit (decide (j.val < v.val))) (.var (f j))
  let all := anyOf fun j => Expr.var (f j)
  either (both (.var (f v)) (eqBit earlier false))
    (both (.bit (decide (v.val = 0))) (eqBit all false))

theorem pick_eval (f : Fin n → I) (v : Fin n) (x : I → Bool) :
    (pick f v).eval x = decide (v = readHot (x ∘ f)) := by
  let y := x ∘ f
  let first (xs : List (Fin n)) := xs.foldr (fun i r => if y i then i else r) (0 : Fin n)
  have start (xs : List (Fin n)) (ord : xs.Pairwise (· < ·)) :
      (∃ j ∈ xs, y j = true) →
        y (first xs) = true ∧ ∀ k ∈ xs, y k = true → first xs ≤ k := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      obtain ⟨less,tail⟩ := List.pairwise_cons.mp ord
      intro mem
      rw [show first (j::xs) = if y j then j else first xs from rfl]
      split
      · rename_i eq
        refine ⟨eq,fun k hk _ => ?_⟩
        rcases List.mem_cons.mp hk with rfl|h
        · exact le_rfl
        · exact (less k h).le
      · rename_i eq
        have aux : ∃ k ∈ xs, y k = true := by
          obtain ⟨k,hk,hit⟩ := mem
          exact ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; contradiction),hit⟩
        obtain ⟨hit,least⟩ := ih tail aux
        refine ⟨hit,fun k hk h => least k ?_ h⟩
        exact (List.mem_cons.mp hk).resolve_left (by rintro rfl; contradiction)
  have miss (xs : List (Fin n)) (h : ∀ j, y j ≠ true) : first xs = 0 := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simpa only [first,List.foldr_cons,ite_eq_right (h j)] using ih
  apply Bool.eq_iff_iff.mpr
  simp only [pick,either,both,eqBit,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,← Bool.not_eq_true,any_eval,not_exists,not_and]
  change (y v = true ∧ ∀ j, j.val < v.val → y j ≠ true) ∨
    (v.val = 0 ∧ ∀ j, y j ≠ true) ↔ v = first (List.finRange n)
  by_cases ex : ∃ j, y j = true
  · obtain ⟨hit,least⟩ := start (List.finRange n) (List.pairwise_lt_finRange n)
      (by simpa using ex)
    constructor
    · rintro (⟨yes,no⟩|⟨_,no⟩)
      · exact le_antisymm (le_of_not_gt fun h => no _ h hit) (least _ (List.mem_finRange _) yes)
      · exact (no _ hit).elim
    · rintro rfl
      exact .inl ⟨hit,fun j hj yj => (not_lt_of_ge (least j (List.mem_finRange _) yj)) hj⟩
  · have no := not_exists.mp ex
    rw [miss _ no]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩)
      · exact (no v h).elim
      · exact Fin.ext h
    · rintro rfl; exact Or.inr ⟨rfl,no⟩

theorem pick_size (f : Fin n → I) (v : Fin n) :
    (pick f v).size ≤ 3*n+5 := by
  have a := any_size (d:=1) (fun j => both (.bit (decide (j.val < v.val))) (.var (f j)))
    (fun _ => le_rfl)
  have b := any_size (d:=0) (fun j => Expr.var (f j)) (fun _ => le_rfl)
  simp only [pick,either,both,eqBit,Expr.size,Fintype.card_fin] at *
  omega

variable {p : Profile} {u c : ℕ} [NeZero u] [NeZero c]

def fromTap (z : Packet p u c) (v : Fin u) : Feed p → Expr (Tap p u)
  | .active => pick Tap.op 15
  | .hot => .lut (fun a b d => if a then b else d) (pick Tap.op 15)
      (pick Tap.user v) (.bit (decide (v.val = 0)))
  | .bank b => .var (.bank v b)
  | .reply b => .var (.reply b)
  | .latch b => .var (.latch b)
  | .slot b => .var (.slot b)
  | .pub l => .bit (literal z v l)

theorem fromTap_size (z : Packet p u c) (v : Fin u) (b : Feed p) :
    (fromTap z v b).size ≤ 3*u+71 := by
  have op := pick_size (Tap.op (p:=p) (u:=u)) 15
  have ix := pick_size (Tap.user (p:=p)) v
  cases b <;> simp only [fromTap,Expr.size] <;> omega

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem tap_eval (x : board) (v : Fin U) (b : Feed p) :
    (fromTap z v b).eval (values a j (caps:=caps) i x) = fields a j z i x v b := by
  have h : (pick Tap.op 15).eval (values a j (caps:=caps) i x) = fields a j z i x v .active := by
    rw [pick_eval]
    change decide ((15 : Fin 20) = _) = decide (_ = 15)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,eq_comm,Fin.ext_iff]
    rfl
  cases b with
  | active => exact h
  | hot =>
    rw [fromTap,Expr.eval,h,pick_eval,Expr.eval,hot_eq]
    split
    · rfl
    · simp only [Fin.ext_iff,Fin.val_zero]
  | _ => rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route

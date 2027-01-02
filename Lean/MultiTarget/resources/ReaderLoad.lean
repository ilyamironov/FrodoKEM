import ReaderPortCount
import ReaderPublic
import ReaderRanked
import StageInputs

/-! A preparation gate sees at most one user's fields and one
challenge. We prove locality against the actual staged predicate,
including the saved private-bank assignment. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open MatrixOracle (Packet)
open Stage (LoadKey MatchKey knownKey challengeData requestKey requestArg requestData matchKey matchTest)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u c w d : ℕ} [NeZero u] [NeZero c]
  {U C : ℕ → ℕ} [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]
  {k : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

abbrev Match (p : Profile) := Derive p ⊕ Final p

local instance queryInhabited (p : Profile) : Nonempty (Query p) :=
  ⟨(⟨fun _ _ => 0,fun _ _ => 0⟩,Vector.replicate _ 0),none⟩
local instance matchInhabited (p : Profile) : Nonempty (Match p) :=
  ⟨.inl (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)⟩

def loadAtNumber (x : Packet p u c) (z : ℕ) : LoadKey p :=
  let a := z / Fintype.card (Data p)
  let t := valueAt (Data p) (z % Fintype.card (Data p))
  let j := a-1
  let l := j-u*c
  if a < 1 then knownKey none t
  else if j < u*c then knownKey (challengeData (challenge x (index0 u (j/c)) (index0 c (j%c)))) t
  else
    let i := index0 u (l/Fintype.card (Query p))
    let q := valueAt (Query p) (l%Fintype.card (Query p))
    requestKey (x.1.keys i) (x.1.fallback i) (requestArg q) (requestData t)

def matchAtNumber (x : Packet p u c) (z : ℕ) : MatchKey p :=
  let j := z / Fintype.card (Match p)
  let i := index0 u (j/c)
  matchKey (x.1.keys i) (matchTest (challenge x i (index0 c (j%c)))
    (valueAt (Match p) (z % Fintype.card (Match p))))

theorem load_number (x : Packet p u c) (e : Address p u c × Data p) :
    loadAtNumber x (Rank.position e) = Stage.loadAt x e := by
  rcases e with ⟨a,t⟩
  unfold loadAtNumber
  rw [(split_rank a t).1,(split_rank a t).2,valueAt_pos]
  rcases a with _|⟨i,j⟩|⟨i,q⟩
  · rfl
  · have h := Rank.position_lt (i,j)
    have h₁ := (split_rank i j).1
    have h₂ := (split_rank i j).2
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    rw [Fintype.card_fin] at h₁ h₂
    simp only [Rank.position_some,Rank.position_inl,Nat.add_sub_cancel,
      Nat.succ_lt_succ_iff,Nat.not_lt_zero,ite_false,h,ite_true,h₁,h₂,Rank.position_fin,
      index0_val]
    rfl
  · have hc : Fintype.card (Source.Adaptive.Readout.Slot u c) = u*c := by
      simp only [Source.Adaptive.Readout.Slot,GHS5.Slot,Fintype.card_prod,Fintype.card_fin]
    simp only [Rank.position_some,Rank.position_inr,hc,Nat.add_sub_cancel,
      Nat.succ_lt_succ_iff,Nat.not_lt_zero,ite_false,Nat.not_lt.mpr (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,(split_rank i q).1,(split_rank i q).2,valueAt_pos,Rank.position_fin,
      index0_val]
    rfl

theorem match_number (x : Packet p u c) (e : Source.Adaptive.Readout.Slot u c × Match p) :
    matchAtNumber x (Rank.position e) = Stage.matchAt x e := by
  rcases e with ⟨⟨i,j⟩,a⟩
  have h₁ := (split_rank i j).1
  have h₂ := (split_rank i j).2
  rw [Fintype.card_fin] at h₁ h₂
  unfold matchAtNumber
  rw [(split_rank (i,j) a).1,(split_rank (i,j) a).2,valueAt_pos]
  simp only [h₁,h₂,Rank.position_fin,index0_val]
  rfl

variable (sz : Sizes U C)

/-- Select over the two projected request fields before fetching the key.
A derivation skips the fallback lookup. An impossible output
skips both lookups. -/
def requestKeyAt (owner : Counter (packetInput p U C true) d k)
    {a : ∀ n, Packet p (U n) (C n) → List ℕ → Option (Field p × Salt p)}
    {v : ∀ n, Packet p (U n) (C n) → List ℕ → Option (Field p × Field p)}
    (arg : Read (packetInput p U C true) d a) (result : Read (packetInput p U C true) d v) :
    Read (packetInput p U C true) d (fun n x r =>
      let i := index0 (U n) (k n x r)
      requestKey (x.1.keys i) (x.1.fallback i) (a n x r) (v n x r)) := by
  refine result.branchRead (body:=fun z n x r =>
    let i := index0 (U n) (k n x r)
    requestKey (x.1.keys i) (x.1.fallback i) (a n x r) z) ?_
  rintro (_|⟨digest,y⟩)
  · exact Read.const (LoadKey.check (.known false))
  refine arg.branchRead (body:=fun t n x r =>
    let i := index0 (U n) (k n x r)
    requestKey (x.1.keys i) (x.1.fallback i) t (some (digest,y))) ?_
  rintro (_|⟨m,s⟩)
  · let ok := (fallbackAt owner sz).map (fun fb => decide (fb = y))
    refine (ok.chooseRead ((keyAt owner sz).map (fun pk => LoadKey.check (.digest pk digest)))
      (Read.const (LoadKey.check (.known false)))).congr ?_
    intro n x r _
    simp only [requestKey,decide_eq_true_eq]
    split <;> rfl
  · exact (keyAt owner sz).map (fun pk => LoadKey.derive pk digest m s y)

def loadBank (z : Counter (packetInput p U C true) d k) :
    Read (packetInput p U C true) d (fun n x r => loadAtNumber x (k n x r)) :=
  let u : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let c : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
    (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)
  let a := z.div (Counter.const (Fintype.card (Data p)))
  let t := readValue (Data p) (z.mod (Counter.const (Fintype.card (Data p))))
  let j := a.sub (Counter.const 1)
  let l := j.sub (u.mul c)
  let sel := (challengeAt (j.div c) sz (j.mod c)).map challengeData
  let owner := l.div (Counter.const (Fintype.card (Query p)))
  let qry := readValue (Query p) (l.mod (Counter.const (Fintype.card (Query p))))
  ((Read.lt a (Counter.const 1)).chooseRead (t.map (knownKey none))
    ((Read.lt j (u.mul c)).chooseRead
      ((sel.pair t).map (fun b => knownKey b.1 b.2))
      (requestKeyAt sz owner (qry.map requestArg) (t.map requestData)))).congr
    (by intros; simp only [loadAtNumber,decide_eq_true_eq])

def matchKeyAt (owner : Counter (packetInput p U C true) d k)
    {v : ∀ n, Packet p (U n) (C n) → List ℕ → Bool ⊕ Field p}
    (test : Read (packetInput p U C true) d v) :
    Read (packetInput p U C true) d (fun n x r =>
      matchKey (x.1.keys (index0 (U n) (k n x r))) (v n x r)) := by
  refine test.branchRead (body:=fun t n x r =>
    matchKey (x.1.keys (index0 (U n) (k n x r))) t) ?_
  rintro (b|digest)
  · exact Read.const (MatchKey.known b)
  · exact (keyAt owner sz).map (fun pk => MatchKey.digest pk digest)

def matchBank (z : Counter (packetInput p U C true) d k) :
    Read (packetInput p U C true) d (fun n x r => matchAtNumber x (k n x r)) :=
  let c : Counter (packetInput p U C true) d (fun n _ _ => C n) :=
    (Counter.unary sz.caps 1).congr (fun _ _ _ _ => one_mul _)
  let j := z.div (Counter.const (Fintype.card (Match p)))
  let e := readValue (Match p) (z.mod (Counter.const (Fintype.card (Match p))))
  let record := challengeAt (j.div c) sz (j.mod c)
  matchKeyAt sz (j.div c) ((record.pair e).map (fun b => matchTest b.1 b.2))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus

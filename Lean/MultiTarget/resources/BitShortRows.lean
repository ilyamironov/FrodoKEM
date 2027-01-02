import BitShortRead
import BitRowsCost
import RouteEmbedBank

/-! A single digest command sequence shared by a whole public-key bank.
Lanes of user i are injected into slice i. All users reuse the scratch
suffix and the two oracle ports, including when their keys coincide. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private Physical.HistoryGate.join_inj from RouteEmbedBank

variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w : ℕ)

abbrev Wide (p : Profile) (u w : ℕ) := Op p (Rows.slots p u+(w+1))

def place (p : Profile) (w : ℕ) (i : Fin u) :
    Fin (field p+(w+1)) ↪ Fin (Rows.slots p u+(w+1)) where
  toFun := Fin.addCases
    (fun j => Fin.castAdd (w+1) (finProdFinEquiv (i,j)))
    (fun j => Fin.natAdd (Rows.slots p u) j)
  inj' := by
    apply Physical.HistoryGate.join_inj
    · intro j l h
      simpa using h
    · intro j l h
      simpa using h
    · intro j l
      exact Physical.Suffix.ne _ _

theorem scratch (p : Profile) (w : ℕ) (i : Fin u) :
    place p w i (ctrl p w) = Fin.natAdd (Rows.slots p u) (0 : Fin (w+1)) := by
  simp only [ctrl,place,Function.Embedding.coeFn_mk,Fin.addCases_right]

theorem target (p : Profile) (w : ℕ) (i : Fin u) (j : Fin (field p)) :
    place p w i (Fin.castAdd (w+1) j) = Fin.castAdd (w+1) (finProdFinEquiv (i,j)) := by
  simp only [place,Function.Embedding.coeFn_mk,Fin.addCases_left]

theorem taps_placed (i : Fin u) :
    Placement.lift (place p w i) (samples (digest (keys i)) w (List.finRange (field p))) =
      samples (pick keys) w (Rows.slice p i) := by
  unfold samples Rows.slice
  rw [← List.map_reverse]
  change _ = ((List.finRange (field p)).reverse.map
    (fun j => finProdFinEquiv (i,j))).flatMap (sampleBit (pick keys) w)
  generalize (List.finRange (field p)).reverse = ys
  induction ys with
  | nil => rfl
  | cons j ys ih =>
    rw [List.flatMap_cons,Placement.lift_append,ih,List.map_cons,List.flatMap_cons]
    simp only [sampleBit,digest,lane,pick,Equiv.symm_apply_apply,capture,Placement.lift,
      List.map_cons,List.map_nil,Placement.op,target]

theorem placed (i : Fin u) :
    Placement.lift (place p w i) (program (digest (keys i)) w) = Rows.chunk keys w i := by
  rw [row_program,Rows.chunk,batchAt,batchAt]
  simp only [Placement.lift_append,taps_placed]
  simp only [ask,Placement.lift,List.map_cons,List.map_nil,
    query,addr,row,Placement.op,Placement.wire]
  simp only [place,Function.Embedding.coeFn_mk,Fin.addCases_right]

def assemble (cs : List Code) : List (Fin u) → Option (List (Wide p u w))
  | [] => some []
  | i::is => (unroll (keys i) w cs (lanes p)).bind fun gs =>
    (assemble cs is).map (Placement.lift (place p w i) gs ++ ·)

theorem assemble_commands (xs : List (Fin u)) :
    assemble keys w (commands p) xs = some (xs.flatMap (Rows.chunk keys w)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [assemble,unroll_commands,Option.bind_some,ih,Option.map_some,placed,List.flatMap_cons]

theorem assemble_count (cs : List Code) (xs : List (Fin u)) (ops : List (Wide p u w))
    (ok : assemble keys w cs xs = some ops) : ops.length = xs.length * cs.length := by
  induction xs generalizing ops with
  | nil =>
    simp only [assemble,Option.some.injEq] at ok
    subst ops
    simp
  | cons i xs ih =>
    simp only [assemble,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    rw [List.length_append,Placement.length_lift,unroll_count _ _ _ _ _ ha,ih b hb,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch

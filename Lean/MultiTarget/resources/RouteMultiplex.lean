import RouteEvents
import RouteExact
import RouteRead

/-! All completions, including unused patterns of the oracle bank, receive
a branch. A branch can have its own number of saved history entries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}


def env (p : Profile) (d : Bits (MatrixOracle.slots p)) : Tape p × Table p :=
  Loader.unpack p (Fetch.memory (MatrixOracle.index p) d)

theorem saved_eq (h : Tape p) (T : Table p) :
    env p (Fetch.saved (MatrixOracle.index p) h T) = (h,T) := by
  rw [env,Fetch.memory_saved,Loader.unpack_loaded]

def operating (r : Run p u c w q) (b : Pass) (j : ℕ) :=
  (tick r.tree r.height b j).eval (Physical.emptyEntry p w)

variable (F : Batch p u c w q)

def branch (d : Bits (MatrixOracle.slots p)) := F (env p d).1 (env p d).2

def ExactBatch : Prop :=
  ∀ h T b j, Exact p (operating (F h T) b j)

def reach (b : Pass) (j : ℕ) (n : ℕ) :=
  Together (D:=fun d => Physical.Label p w (branch F d).height)
    (fun d => operating (branch F d) b j) p n

theorem reach_some (good : ExactBatch F) (b : Pass) (j : ℕ) :
    ∃ n, reach F b j n :=
  allArms (D:=fun d => Physical.Label p w (branch F d).height)
    (fun d => operating (branch F d) b j) (fun _ => good _ _ _ _)

theorem injective (w q k : ℕ) (hn : n ≤ 2*q) :
    Function.Injective (baseLayout p w q k hn).label := by
  intro a b h
  have bound (i : Physical.Label p w n) :
      Physical.cost p w n i ≤ 2*(q+q)+Fintype.card (Derive p) :=
    (StructPort.Measured.count (Control.visible (Physical.Base p w) (Entry p w) n i).2).trans
      (Nat.le_add_left _ _)
  exact (Physical.layout (canonical p) (2*(q+q)+Fintype.card (Derive p)) (2*q) k
    (Classical.arbitrary (Field p)) (Physical.emptyEntry p w) hn).faithful a b (bound a) (bound b) h

abbrev rawWidth (p : Profile) (w q k : ℕ) :=
  MatrixOracle.slots p + (innerWidth p w q k + 1)

def rows (k : ℕ) :
    (Σ d, Physical.Label p w (branch F d).height) ↪ Register p (rawWidth p w q k) where
  toFun x := Fetch.view p _ (innerWidth p w q k)
    (x.1,(baseLayout p w q k (branch F x.1).fits).label x.2)
  inj' := by
    rintro ⟨d,i⟩ ⟨d',j⟩ h
    have he := (Fetch.view p _ (innerWidth p w q k)).injective h
    have eq : d = d' := congrArg Prod.fst he
    subst d'
    exact congrArg (Sigma.mk d) (injective w q k (branch F d).fits (congrArg Prod.snd he))

theorem raw_le (p : Profile) (w q k : ℕ) : k ≤ rawWidth p w q k := by
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_succ _)
  unfold innerWidth Physical.extra
  exact le_trans (le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint

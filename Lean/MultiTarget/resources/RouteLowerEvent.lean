import RouteLowerScan

/-! Each choice of the untouched work bits yields a distinct accepting
label with a blank reply register and an empty sparse database. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Lower
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k u c : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def spectators (p : Profile) (w : ℕ) : Bits w ↪ Physical.Label p w 0 where
  toFun x :=
    let v := Source.blank p w false
    (Classical.arbitrary (Field p), (v.1,v.2.1,v.2.2.1,Fin.cons true x),fun _ => none)
  inj' := by
    intro x y h
    funext i
    simpa using congrArg (fun v : Physical.Label p w 0 => v.2.1.2.2.2 i.succ) h

theorem small (x : Bits w) : Physical.cost p w 0 (spectators p w x) ≤ 2*(q+q) := by
  change (QuantumSparseStorage.encode (fun _ : Derive p => (none : Option (Seed p)))).val.length ≤ _
  rw [QuantumSparseStorage.encode_empty]
  exact Nat.zero_le _

def finalEvent (p : Profile) (w : ℕ) : Finset (Physical.Base p w) :=
  {Classical.arbitrary (Field p)} ×ˢ ((Finset.univ.filter
    (fun z : Source.Wires p w => z.2.2.2 0)) ×ˢ Finset.univ)

theorem yes (x : Bits w) : (spectators p w x : Physical.Base p w) ∈ finalEvent p w := by
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_singleton.mpr rfl,Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

def trivialRun (p : Profile) [LinearOrder (Derive p)] (u c w q : ℕ) : Run p u c w q :=
  ⟨0,Nat.zero_le _,.done (finalEvent p w)⟩

private theorem equal_run (r s : Run p u c w q) (h : r.height = s.height)
    (g : r.tree = s.tree) : r = s := by
  cases r; cases s; congr

theorem nil_run {users work : ℕ → ℕ} (a : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users n) cap) (nil : a.code n z.1.keys = []) (h : Tape p) (T : Table p) :
    programs a n cap z h T = trivialRun p (users n) cap (work n) (a.uniform.time n) := by
  apply equal_run
  · simp only [programs,Source.Family.strategy,Source.strategy,nil,Source.run,Parallel.compile,
      Wire.emit,Transport.height,trivialRun]
  · simp only [programs,Source.Family.strategy,Source.strategy,nil,Source.run,Parallel.compile,
      Wire.emit,Transport.realize,Branch.Tree.lower,trivialRun]
    rfl

theorem read_min (F : Batch p u c w q)
    (nil : ∀ h T, F h T = trivialRun p u c w q) (m : GHS5.Slot u c → Field p) (k : ℕ) :
    2^w ≤ (check (readTable F m k none)).length := by
  let s : Bits (MatrixOracle.slots p) := fun _ => false
  let L := baseLayout p w q k (Nat.zero_le (2*q))
  have size : Fintype.card (Bits w) = 2^w := by
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [←size]
  refine accept_min L (fun y => none = (none : Option ℕ) ∧
    Control.visible _ _ 0 y ∈ finalEvent p w) _ s ?_ (spectators p w) small
      (fun i => ⟨rfl,yes i⟩)
  have eq : F = fun _ _ => trivialRun p u c w q := funext fun h => funext (nil h)
  rw [eq]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Lower

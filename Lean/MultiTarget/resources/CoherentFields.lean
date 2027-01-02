import CoherentMove

/-! Actions that leave the database in place. Selection writes to the
specified record and the reply swap acts also on dirty reply values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Coherent
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}

open SparseDB
open QuantumDecapInstrument.Sequence

def xorPort {D Y Z : Type} (P : Port D Y Z) (f : D → Y) : Equiv.Perm Z where
  toFun z := P.write (f (P.address z)) z
  invFun z := (P.write (f (P.address z))).symm z
  left_inv := by intro z; simp [P.fixed]
  right_inv := by
    intro z
    have e (y : Y) : P.address ((P.write y).symm z) = P.address z := by
      simpa using (P.fixed y ((P.write y).symm z)).symm
    simp [e]

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower

def localPort {D Y : Type} (P : Port D Y (Source.Wires p w)) (f : D → Y) :
    Move (SparseDB.weight (X:=Derive p) (R:=Seed p)) (Ports.work (fixedQuery P f)) where
  pull := (xorPort P f).symm.prodCongr (Equiv.refl _)
  preserve _ := rfl
  row s x := by
    rw [Ports.work_apply]
    rfl

def swapValue {I M : Type} [Fintype I] [Fintype M] (wt : I → ℕ) (a b : M) :
    Move (right wt) (Branch.switch I a b) :=
  ⟨((Equiv.swap a b).prodCongr (Equiv.refl _)).symm,fun _ => rfl,fun _ _ => rfl⟩

def swapped (w d : ℕ) (a b : Field p) :
    Move (Physical.cost p w d)
      (Control.liftGate (Entry p w) (Branch.switch _ a b) d) :=
  Move.history _ (swapValue _ a b) d

def output (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p) (d : ℕ)
    (o : Pulse.Output p w u) : Unitary (Label p w d) :=
  (Pulse.meaning V T g b o).eval (emptyEntry p w) d

variable (V : View p u c) (T : Table p) (g : G₁ p) (b : Field p) (w d : ℕ)

def digest (j : ℕ) : Move (Physical.cost p w d) (output V T g b d (some (.digest,j))) :=
  Move.history _ (Move.spectator (Field p)
    (localPort (p:=p) (w:=w) (QuantumMeasuredParallel.g1 (0 : Fin 1)) g)) d

def reply (i : Fin u) (ct : Source.Cipher p) (x : Option (Derive p)) (j : ℕ) :
    Move (Physical.cost p w d) (output V T g b d (some (.response i ct x,j))) :=
  swapped w d b (SeedOnly.response V.tables V.pk i ct.1 ct.2 x)

def restore (r : Field p) (j : ℕ) :
    Move (Physical.cost p w d) (output V T g b d (some (.restore r,j))) :=
  swapped w d r b

def storeReply (j : ℕ) :
    Move (Physical.cost p w d) (output V T g b d (some (.saveReply,j))) :=
  Move.save _ (emptyEntry p w) (fun x : Base p w => .inr x.1) j d

def select (i : Fin u) (ct : Source.Cipher p) (j : ℕ) :
    Move (Physical.cost p w d) (output V T g b d (some (.select i ct,j))) :=
  Move.save _ (emptyEntry p w)
    (fun x : Base p w => .inl (.inr (Transport.select V i ct.1 ct.2 x.2))) j d

def lastHash :
    Move (Physical.cost p w d) (Control.liftGate (Entry p w)
      (Branch.large (Field p) (Ports.work
        (fixedQuery (QuantumMeasuredParallel.finalHash (0 : Fin 1)) V.tables.final))) d) :=
  Move.history _ (Move.spectator (Field p)
    (localPort (p:=p) (w:=w) (QuantumMeasuredParallel.finalHash (0 : Fin 1)) V.tables.final)) d

end
end Frodo.Security.SeedOnly.UniformGate.Coherent

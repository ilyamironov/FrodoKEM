import SynthScanHit

/-! A single user's inputs to the row marker. Only the hot user's
comparison tests both occupancy bits and salt. The owner search uses
digest equality alone, even when several registered digests coincide. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open RowCheck (SlotRow unpack tags)

structure Input (p : Profile) where
  hot : Bool
  digest : Field p
  key : Pub p
  matrix : MatrixOracle.Matrix p
  ct : Body p
  salt : Salt p
  slot : Option (SlotRow p)
  reply : Bits (rowBits p)
  deriving Fintype

variable {p : Profile} {u : ℕ}

def chosen (r : Input p) : Bool :=
  r.hot && decide (tags p (unpack p r.slot).1 = tags p (true,true,r.digest,r.salt))

def same (r : Input p) : Bool :=
  decide (r.digest = (unpack p r.slot).1.2.2.1)

def body (r : Input p) : Bool :=
  decide (r.ct = MatrixOracle.fromRow r.matrix r.key (unpack p r.slot).2.1
    (Arithmetic.response p r.reply))

def inputs (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
    (dg : Fin u → Field p) (who : Fin u) (ct : Body p) (salt : Salt p)
    (o : Option (SlotRow p)) (ans : Bits (rowBits p)) (i : Fin u) : Input p :=
  ⟨decide (i = who),dg i,keys i,A i,ct,salt,o,ans⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark

import RouteRead

/-! The same sparse read after token serialization and decoding.
Readdressing the wires does not change the primitive charge. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open PrivateCoins Rewind Assembly QuantumChallengeCell
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a q : ℕ}

open QuantumSparseStorage (encode asTable sparseRead encode_update split_workspace SparseKet)
open Figure5MeasuredCompiler (compressedRead_sum)
open SparseDB (weight Within)
open Source (Wires)
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "D" => DB (Derive p) (Seed p)
local notation "I" => Wires p w × D
variable (h : Tape p) (T : Table p) (q : ℕ) (cx : Address (Derive p) a)

open Simulation Structural.Control

theorem positive (p : Profile) (w a q : ℕ) : 0 < width p w a q := by
  unfold width
  omega

def tokens (p : Profile) (w a q : ℕ) :=
  Route.streamPos (program p w a q) (positive p w a q)

theorem parsed (u : State I) (hu : Within weight q u) :
    gate h T (Route.bootPos (tokens p w a q) (positive p w a q)) ((layout q cx w).pack u) =
      (layout q cx w).pack (Frame.gRead (sourcePort h w) u) := by
  rw [tokens,Route.parsePos]
  exact query h T q cx u hu

theorem price (p : Profile) (w a q d : ℕ) :
    blockPhysical d (program p w a q) =
    blockPhysical d (Route.query p q a (8*p.seedSEBytes)) :=
  Placement.physical_lift _ _ _

variable (p : Profile) {cap addrBits work d : ℕ → ℕ}

theorem space_poly (hq : Poly cap) (ha : Poly addrBits) (hw : Poly work) :
    Poly (fun i => width p (work i) (addrBits i) (cap i)) :=
  (Route.query_space_poly hq ha (Poly.const (8*p.seedSEBytes))).add
    ((Poly.const (Figure5LimitedEncoding.bits p)).add (hw.add (Poly.const 1)))

theorem tokens_poly (hq : Poly cap) (ha : Poly addrBits) (hw : Poly work) :
    Poly (fun i => (tokens p (work i) (addrBits i) (cap i)).length) := by
  refine Route.streamPos_poly (fun i => program p (work i) (addrBits i) (cap i))
    (fun i => positive p _ _ _) (space_poly p hq ha hw) ?_
  have b := Poly.const (8*p.seedSEBytes)
  have rt := (Poly.const 156).mul (Simulation.routing (hq.add (Poly.const 2)) ha b)
  refine (((rt.add ((Poly.const 69).mul b)).add (Poly.const (BitLinear.gates (p.secBytes*8)))).add
    (Poly.const 6)).of_le ?_
  intro i
  rw [program,ops,Placement.length_lift]
  exact Route.query_length p _ _ _

theorem time_poly (hq : Poly cap) (ha : Poly addrBits) (hd : Poly d) (work : ℕ → ℕ) :
    Poly (fun i => blockPhysical (d i) (program p (work i) (addrBits i) (cap i))) := by
  simp_rw [price]
  exact Route.query_time_poly p hq ha (Poly.const _) hd

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Measured

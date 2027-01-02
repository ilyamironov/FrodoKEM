import MonitorOutput
import MonitorSharedBound
import MonitorSplit
import UniformDraw

/-! A public test using only binary draws and the seeded interpretation
of the actual printed words. The capacity is fixed before any packet,
shared table, coefficient vector or amplification draw is supplied. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (b : Engine a sz)
    (j : ℕ)
local notation "Q" => a.uniform.time j

def ceilingCalls := capacity Q (U j) (b.print.uniform.time j / 2) 0
local notation "q₀" => ceilingCalls a sz b j

theorem ceiling_poly : Poly (ceilingCalls a sz b) :=
  joint_clock_poly a sz b (fun _ => 0) (Poly.const 0)

theorem within_ceiling (z : Packet p (U j) (C j)) :
    (parsed a sz b j z AddressWire.run).program.calls ≤ q₀ := by
  have hl := engine_size a sz b j z
  have h : (AddressWire.run (b.code j z)).calls ≤ b.print.uniform.time j / 2 :=
    (AddressWire.count_le _).trans (by omega)
  rw [parsed,private_reads,ceilingCalls,capacity]
  simp only [mul_zero,zero_add,one_mul]
  gcongr

def testBits (A : MatrixOracle.Oracle p) (q l : ℕ) : Wire.Guess p (U j) (C j) :=
  fun pk fb m ct s w mode =>
    let v : Wire.PublicData p (U j) (C j) := ⟨fun i => (pk (i,0)).1,fb,s,w,ct,m⟩
    let z := (v,MatrixOracle.registered A v.keys)
    ((flat _).map (Wire.coefficients p (Program.total mode q))).bind fun seed =>
      binaryOutput (actual a sz b j z seed) (pk (0,0)).2 l

theorem bit_equation (base : Ietf.Primitives) (k : ExecutesBody a sz b)
    (q l : ℕ) :
    testBits a sz b j (ofBase p base) q l =
      binaryGuess (Assembly.emit (build a sz b j (ofBase p base)) (Q+Q)) q l := by
  funext pk fb m ct s w mode
  let v : Wire.PublicData p (U j) (C j) := ⟨fun i => (pk (i,0)).1,fb,s,w,ct,m⟩
  let z := (v,MatrixOracle.registered (ofBase p base) v.keys)
  unfold testBits binaryGuess
  apply congrArg (PMF.bind _)
  funext coin
  apply congrArg (PMF.bind _)
  funext draw
  exact trial_congr (k.agrees a sz b j z (pk (0,0)).2 base coin) (index l draw).val

def bitBranch (base : Ietf.Primitives) (q l : ℕ) (mode : Public.Mode) (side : Bool) :=
  Hybrid.win (Public.branch (plainKeys p base (U j) (C j)) (plainEnc p base)
    (drawTest (testBits a sz b j (ofBase p base) q l) mode) side)

theorem physical_at (base : Ietf.Primitives) (k : ExecutesBody a sz b)
    (q : ℕ) (enough : ∀ z : Packet p (U j) (C j), (parsed a sz b j z AddressWire.run).program.calls ≤ q)
    (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) (side : Bool) :
    bitBranch a sz b j base q l mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side := by
  let B := Assembly.emit (build a sz b j (ofBase p base)) (Q+Q)
  have bound (v : Wire.PublicData p (U j) (C j)) : (B v).program.calls ≤ q :=
    enough (v,MatrixOracle.registered (ofBase p base) v.keys)
  have agree := Assembly.assembled _ _ _ _ _ _ _
    (corresponds a sz b j (fun _ : Unit => base) (k.correct a sz b j) ()).parts
  unfold bitBranch
  rw [bit_equation a sz b j base k,binaryTest_eq _ _ _ _ window]
  exact (Wire.short_eq B q bound base mode side).trans
    (Shared.branch_eq _ base _ _ _ _ _ agree mode side)

theorem physical_branch (base : Ietf.Primitives) (k : ExecutesBody a sz b)
    (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) (side : Bool) :
    bitBranch a sz b j base q₀ l mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side :=
  physical_at a sz b j base k q₀ (within_ceiling a sz b j) l mode window side

def paddedCalls := 3 * AddressWire.Budget.g (printers a sz b) j

theorem within_padded (z : Packet p (U j) (C j)) :
    (parsed a sz b j z AddressWire.run).program.calls ≤ paddedCalls a sz b j := by
  have h := (exact_capacity a sz b j z 0).le.trans (capacity_le a sz b j z 0)
  simpa only [AddressWire.depth,mul_zero,zero_add,one_mul,paddedCalls] using h

theorem padded_branch (base : Ietf.Primitives) (k : ExecutesBody a sz b)
    (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) (side : Bool) :
    bitBranch a sz b j base (paddedCalls a sz b j) l mode side =
      publicCPABranch base (a.strategy j) (C j) Q Q Q (a.fit j) mode side :=
  physical_at a sz b j base k _ (within_padded a sz b j) l mode window side

theorem padded_depth (l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) :
    Program.total mode (paddedCalls a sz b j) =
      AddressWire.depth (AddressWire.Budget.g (printers a sz b) j) (2^l-1) := by
  unfold Program.total AddressWire.depth paddedCalls
  have h : 0 < 2^l := by positivity
  rw [window,show 2*2^l-1 = 2*(2^l-1)+1 by omega]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine

import StageInputs

/-! Mount any clean readout device in the joint physical layout. XOR
the result onto the public signal wire and return all scratch clean. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

open Hardware Routed.Joint
variable [NeZero u] (z : Packet p u c)
  {f : Fn (Input p w u c (2*q)) Unit} (d : Device f)
  (le : Fintype.card (Header p) + (stage z (blank p) d).bits ≤ k)

def applyDevice : List (Op p (lastWire p w q k + 1)) :=
  let a := stage z (blank p) d
  letI := a.finite
  letI := a.rank
  mounted a (wire (p:=p) (A:=a.Room) (k:=k) le w q) heads

theorem applyDevice_length :
    (applyDevice z d le).length ≤ Fintype.card (Header p) +
      (stage z (blank p) d).gates + Fintype.card (Header p) := by
  unfold applyDevice
  exact mounted_length _ _ _

theorem applyDevice_local (g : Op p (lastWire p w q k + 1)) (hg : g ∈ applyDevice z d le) :
    ∃ l, g = .localGate l := by
  unfold applyDevice at hg
  exact mounted_local _ _ _ _ hg

theorem applyDevice_physical (r : ℕ) :
    blockPhysical r (applyDevice z d le) ≤
      (applyDevice z d le).length * localRate (portWidth p) + 1 := by
  unfold applyDevice
  exact mounted_physical _ _ _ _

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (h : Tape p) (T : Table p) (hn : n ≤ 2*q) (x : Physical.Label p w n)

theorem applyDevice_raw :
    Fetch.Pull h T (applyDevice z d le) ((frame h T w q k hn).label x)
      (flipOut (Routed.Joint.output p (innerWidth p w q k)) ((frame h T w q k hn).label x)
        (f (Hardware.eval (prepareFormula z (blank p))
          (raw h T (blank p) (empty p w) (2*q) x)) ())) := by
  let a := stage z (blank p) d
  let _ := a.finite
  letI := a.rank
  have t := mounted_ok (h:=h) (T:=T) a (wire (p:=p) (A:=a.Room) (k:=k) le w q)
    heads ((frame h T w q k hn).label x) (tmp_clean _ h T hn x)
  rw [src_prepared (A:=a.Room) (k:=k) le h T hn x] at t
  exact t

theorem applyDevice_ok :
    Fetch.Pull h T (applyDevice z d le) ((frame h T w q k hn).label x)
      (flipOut (Routed.Joint.output p (innerWidth p w q k)) ((frame h T w q k hn).label x)
        (f (packed (original (context z h T) z.1.candidate (blank p)
          (pad (empty p w) n (2*q) x)) (empty p w) (pad (empty p w) n (2*q) x)) ())) := by
  have t := applyDevice_raw z d le h T hn x
  rw [← raw_pad h T (blank p) (empty p w) hn x] at t
  unfold Hardware.eval at t
  rw [prepareFormula_eval] at t
  exact t

end
end Frodo.Security.SeedOnly.UniformGate.Stage

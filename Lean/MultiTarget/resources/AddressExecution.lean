import AddressWire
import AddressAssembly
import AddressMeter
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Simulation
open Binary (Listing Probe instructions probeInstructions emit emit_lb)

theorem run_size (xs : List (Instr p w)) : (run xs).leaves = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    have one : g.lower.leaves = 1 := by
      cases g with
      | legacy a =>
        rw [Instr.lower,Program.leaves,Program.weighted_reserve]
        cases a <;> rfl
      | _ => rfl
    change g.lower.leaves + (run gs).leaves = _
    rw [one,ih,List.length_cons,Nat.add_comm 1]

def cell (j : Fin (w+1)) (a : Probe p w) : Cell p (Space p (w+1)) :=
  ⟨run a.before,run a.test,run a.oracle,signal p j⟩

theorem traversal (j : Fin (w+1)) (cs : List (Probe p w)) :
    2*((cs.map (cell j)).map (Cell.cost 1 1 1)).sum ≤
      4*(cs.map probeInstructions).sum + 8*cs.length := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have e : (cell j a).cost 1 1 1 = a.before.length+1 + 2*(a.test.length+1) +
        (a.oracle.length+1) := by
      change (run a.before).leaves + 2*(run a.test).leaves + (run a.oracle).leaves = _
      rw [run_size,run_size,run_size]
    rw [e,probeInstructions]
    omega

theorem pass_size (l : Listing p w) (t : ℕ) :
    ((interpret run l).compile t).program.leaves ≤
      4*instructions l + 10*l.probes.length + 7 := by
  rw [Program.leaves,Script.compile_cost]
  change (run l.boot).leaves + 2*(((l.probes.map (cell l.signal)).map (Cell.cost 1 1 1)).sum +
    (run l.tail).leaves) + (2*(l.probes.map (cell l.signal)).length+4)*1 ≤ _
  rw [run_size,run_size,List.length_map,instructions]
  have := traversal l.signal l.probes
  omega

theorem leaves (l : Listing p w) (t : ℕ) :
    ((decoded (p:=p) (w:=w) run (emit l)).compile t).program.leaves ≤ 3*(emit l).length := by
  rw [decoded_emit]
  have := pass_size l t
  have := emit_lb l
  omega

theorem calls (l : Listing p w) (t : ℕ) :
    ((decoded (p:=p) (w:=w) run (emit l)).compile t).program.calls ≤ 3*(emit l).length := by
  rw [Program.weighted_calls]
  exact (Program.weighted_le _ le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans (leaves l t)

def tariffs (p : Profile) (w t q : ℕ) :=
  rate p q + flagRate t (portWidth p + width p (w+1))

def probeFee (q : ℕ) (a : Probe p w) :=
  bill q a.before + 2*bill q a.test + bill q a.oracle

def passFee (q : ℕ) (l : Listing p w) :=
  bill q l.boot + 2*((l.probes.map (probeFee q)).sum + bill q l.tail) +
    (2*l.probes.length+1)*writeCode.length + (phaseSequence true).length + 2

def reflection (p : Profile) (w : ℕ) :=
  reflectionCost _ (binary p (width p (w+1)) (pack p _ (empty p,initial p _)))

def fee (q i : ℕ) (l : Listing p w) :=
  (2*i+1)*passFee q l + i*((phaseSequence false).length + reflection p w)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

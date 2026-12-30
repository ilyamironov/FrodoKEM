import PhysMonitor
import PhysSetup

/-! Apply the compiled monitor to the reference experiment and to the CCA
bound. Neither statement takes a layout, simulation proof or schedule. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open Games Wire
open GHS25.Selector.Shift (Law)
variable [LinearOrder (Derive p)]
    (u c : ℕ) [NeZero u] [NeZero c] (w : ℕ) (src : List (Opcode p))
    (hs : Simple src) (room : demand src ≤ c)

theorem machine_decision (base : Ietf.Primitives) (n : ℕ)
    (v : GHS5.Slot u c → Rich p) (s : GHS5.Slot u c → Salt p)
    (aux : Shared.Coins p u c) (body : GHS5.Slot u c → Body p)
    (m : GHS5.Slot u c → Field p) :
    measureScript ((splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
      ((machineSchedule u c w src hs room).build n
        ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩) =
    UniformGate.decision base ((Printer.family p (fun _ => u) w src).strategy n) c v s aux body :=
  (machine_corresponds u c w src hs room (fun _ : Unit => base) n ()).forward_eq v s aux body m

variable {X : Type} [Fintype X] (μ : Law X) (base : X → Ietf.Primitives)
  (n : ℕ) [Fintype (Setup p u)]

theorem machineCCA (large : 4 ≤ Fintype.card (Seed p)) (δ : ℝ)
    (fail : publicJointFail μ base (fun _ => (Printer.family p (fun _ => u) w src).strategy n) c
      (src.length+1) (src.length+1) (src.length+1)
      (fun _ => (Printer.family p (fun _ => u) w src).fit n) ≤ δ) :
    let a := Printer.family p (fun _ => u) w src
    let b := machineSchedule u c w src hs room
    let q := src.length+1
    let t := q+q
    let L := 2^logWindow t
    let k := pass (b.uniform.time n)
    publicJointAdv μ base (fun _ => a.strategy n) c ≤
      publicLoss μ p base u c q q L (Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _)) δ
        (shortJoint μ base (fun _ => b.code t n) k) ∧
    ∀ l z (j : Fin (2^l)) (_ : PrivateCoins.Coins p (b.bound n l)),
      b.elapsed n t l j z ≤ b.time n t l ∧ b.allocated n t l ≤ b.space n t l := by
  let a := Printer.family p (fun _ => u) w src
  let b := machineSchedule u c w src hs room
  have ok := machine_corresponds u c w src hs room base n
  exact ⟨(uniformCCA a b μ base n ok large δ fail).1,
    fun l z j seed => b.limits n _ l z j seed⟩
end
end Frodo.Security.SeedOnly.UniformGate.Physical

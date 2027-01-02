import PulseEmitGate

/-! Emit indexed local blocks on the serialized matrix packet. The loop
length can depend on both the packet and enclosing registers. The only
indices read are the valid positions of the block. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.PulseEmit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Assembler (ins literal instruction)
open MatrixOracle (Packet serial)
open Streaming (atReg Counter Read Script packetInput)
variable {p : Profile} {U C W : ℕ → ℕ} {d w : ℕ}


abbrev Program (p : Profile) (U C W : ℕ → ℕ) :=
  ∀ n, Packet p (U n) (C n) → List ℕ → List (Local (Header p) (W n+1))

def atLine (g : Program p U C W) : Operand p U C W :=
  fun n z r => ((g n z (r.drop 2))[atReg 1 r]?).getD (.x 0)

structure Lines (p : Profile) (U C W : ℕ → ℕ) (d : ℕ) (g : Program p U C W) where
  count : Counter (packetInput p U C true) d (fun n z r => (g n z r).length)
  cell : Gate p U C W (d+2) (atLine g)

/-- A physical loop supplies its countdown and zero-based index above
the caller's registers. Both registers disappear on return. -/
theorem iterations_ins (xs : List (Local (Header p) (w+1)))
    (f : List ℕ → List (Token p)) (ctx : List ℕ) (i : ℕ)
    (eq : ∀ j (hj : j < xs.length),
      f ((xs.length-j-1)::(i+j)::ctx) = instruction (Op.localGate xs[j])) :
    Streaming.Script.iterations f ctx i xs.length = ins (xs.map Op.localGate) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head := eq 0 (by simp)
    simp only [List.length_cons,Nat.sub_zero,Nat.add_zero,Nat.add_sub_cancel,
      List.getElem_cons_zero] at head
    have tail (j : ℕ) (hj : j < xs.length) :
        f ((xs.length-j-1)::(i+1+j)::ctx) = instruction (Op.localGate xs[j]) := by
      have e := eq (j+1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right,
        show i+(j+1) = i+1+j by omega] at e
      exact e
    rw [List.length_cons,Streaming.Script.iterations,head,ih _ tail]
    rfl

variable {g : Program p U C W}

/-- The alternate interface permits any out-of-range default and avoids
imposing an equality on impossible register configurations. -/
def printIndexed {f : Operand p U C W}
    (count : Counter (packetInput p U C true) d (fun n z r => (g n z r).length))
    (cell : Gate p U C W (d+2) f)
    (ok : ∀ n z r, r.length = d → ∀ j (hj : j < (g n z r).length),
      f n z (((g n z r).length-j-1)::j::r) = (g n z r)[j]) :
    ScriptAt p U C d (fun n z ctx => Assembler.ins ((g n z ctx).map Op.localGate)) :=
  (Streaming.Script.forCounter count cell.print).congr fun n z ctx h =>
    iterations_ins _ _ _ _ (fun j hj => by
      simp only [Nat.zero_add,ok n z ctx h j hj])

def Lines.print (a : Lines p U C W d g) :
    ScriptAt p U C d (fun n z ctx => Assembler.ins ((g n z ctx).map Op.localGate)) :=
  printIndexed a.count a.cell (fun n z ctx _ j hj => by
    change ((g n z ctx)[j]?).getD (.x 0) = _
    rw [List.getElem?_eq_getElem hj]
    rfl)

theorem exact_serialization (a : Lines p U C W d g)
    (n : ℕ) (z : Packet p (U n) (C n)) (ctx : List ℕ) (r : Streaming.Box.Bits) (R : ℕ)
    (hc : ctx.length = d) (hr : (Streaming.store ctx r).length ≤ R) :
    let i := Routine.home n (serial true z)
    let s := Streaming.Box.home [] (Streaming.store ctx r)
    a.print.program.OK i s () i s
      (Assembler.ins ((g n z ctx).map Op.localGate)) (a.print.time n R) :=
  a.print.correct n z ctx r R hc hr

theorem generated (a : Lines p U C W 0 g)
    (n : ℕ) (z : Packet p (U n) (C n)) :
    a.print.uniform.machine.emits n (serial true z) (a.print.uniform.time n)
      (Assembler.ins ((g n z []).map Op.localGate)) :=
  a.print.uniform.generates n z

theorem polynomial (a : Lines p U C W 0 g) : Poly a.print.uniform.time :=
  a.print.uniform.polynomial

end
end Frodo.Security.SeedOnly.UniformGate.Routed.PulseEmit

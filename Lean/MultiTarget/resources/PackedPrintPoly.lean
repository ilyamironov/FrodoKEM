import PackedPrintSparse

/-! Closure of the explicit state and time expressions under changes
of profile. The source clock, scratch allocator and unary widths can
all be different finite programs at different diagonal indices. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Streaming.Box (sizeCap countCost stepCost_poly)
open Streaming.Script (loopStates loopTime loopSize)
open Layer (countTime frame loopCap fixedCost)
namespace Diagonal
variable {N R M K : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {a : ∀ i, Unary (f i)}

structure Good (N : ℕ → ℕ) (a : ∀ i, Unary (f i)) : Prop where
  index : Poly N
  control : Poly (fun i => (a i).machine.states)
  clock : Poly (fun i => (a i).time (N i))

namespace Good
variable (h : Good N a) (s : ℕ)
include h

theorem value : Poly (fun i => f i (N i)) :=
  h.clock.of_le (fun i => by simpa using (a i).length (N i) ())

theorem count (b : Poly R) :
    Poly (fun i => countTime (a i) s (N i) (R i)) := by
  have k := h.clock
  have q := (Poly.const s).mul h.value
  have z := (((((((h.index.add b).add ((Poly.const 2).mul k)).add
    ((Poly.const (2*s)).mul k)).add (Poly.const s)).add (Poly.const 7)).add q).add
    (Poly.const (2*0)))
  have e := z.add (Poly.const 1)
  have v := (Poly.const 5).mul z
  have t := stepCost_poly ((Poly.const 2).mul z)
  exact ((((Poly.const 30).mul e).add
    ((h.index.mul ((Poly.const 1000).mul e)).add ((Poly.const 10000).mul e))).add
    (((k.mul t).add (Poly.const 1)).add
      ((v.mul ((Poly.const 50).mul (v.add (Poly.const 1)))).add (Poly.const 1)))).add q

theorem register (b : Poly R) :
    Poly (fun i => frame (a i) s (N i) (R i)) :=
  (((Poly.const 2).mul (h.count s b)).add (Poly.const 2)).add b

theorem table (t : Poly M) :
    Poly (fun i => loopStates (sizeCap (a i).machine.states s) (M i)) := by
  have sz : Poly (fun i => sizeCap (a i).machine.states s) :=
    (Poly.const _).add ((Poly.const 3).mul
      ((((h.control.add (Poly.const 1)).mul (Poly.const 9)).mul (Poly.const _)).add (Poly.const _)))
  exact sz.add ((Poly.const _).add ((Poly.const _).add
    ((Poly.const _).add ((Poly.const 2).mul (t.add (Poly.const _))))))

theorem steps (b : Poly R) (t : Poly M) :
    Poly (fun i => loopTime (countTime (a i) s (N i) (R i)) (R i) (M i)) := by
  have k := h.count s b
  have e := (h.register s b).add (Poly.const 1)
  exact k.add (((Poly.const 100).mul e).add
      ((k.mul (((Poly.const 3000).mul e).add t)).add (((Poly.const 1000).mul e).mul e)))

theorem loop (b : Poly R) (t : Poly M) :
    Poly (fun i => loopCap (a i) s (N i) (R i) (M i)) :=
  ((Poly.const 2).mul (h.table s t)).add ((Poly.const 2).mul (h.steps s b t))

theorem unary (d : ℕ) (b : Poly R) :
    Poly (fun i => (Ticker.size (d:=d) (a i)).cap (N i) (R i)) :=
  (h.table 1 (Poly.const 4)).add (h.steps 1 b (Poly.const 4))

end Good

theorem fixed {P : ℕ → Profile} (port : Poly (fun i => portWidth (P i))) (k : ℕ) :
    Poly (fun i => fixedCost (P i) k) :=
  (Poly.const 2).mul ((((Poly.const k).mul ((Poly.const 23).add
    ((Poly.const 2).mul port))).add (Poly.const k)).add (Poly.const 2))

theorem constant (d : ℕ) (k : Poly K) :
    Poly (fun i => (Ticker.const (d:=d) (K i)).cap (N i) (R i)) :=
  (Poly.const 2).mul (k.add (Poly.const 1))

end Diagonal
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed

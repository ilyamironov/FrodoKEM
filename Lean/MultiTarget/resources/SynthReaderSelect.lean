import SynthReaderParse
import CoherentPayloadSweep

/-! One address space for all three tick sweeps. The same row addresses
are used in the forward and inverse images. Their output is the pair
of physical circuits on the common history/payload board. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Wire Hardware QuantumSparseStorage.Reversible
open Structural.Control StructPort.Route
open Source.Adaptive.Readout.Packed
open Tick.Sweep (board wires)
namespace Selector

abbrev Phase (q : ℕ) := Fin 1 ⊕ (Fin (q+q) ⊕ Fin (q+q))

def pass : Phase q → Pass
  | .inl _ => .boot
  | .inr (.inl i) => .pre i.val
  | .inr (.inr i) => .post i.val

def count (q : ℕ) := (1 + ((q+q)+(q+q))) * (4*q)

def address (q : ℕ) : Phase q × Fin (4*q) ≃ Fin (count q) :=
  let phase : Phase q ≃ Fin (1 + ((q+q)+(q+q))) :=
    ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
  (phase.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem positive (p : Profile) (w u c q n : ℕ) : 0 < wires p w u c q n := by
  unfold wires Tick.payloadWidth Pulse.Payload.width
  omega

variable [NeZero u] (w n : ℕ) (z : Packet p u c)
    (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)

def forward (A : Pass) (j : ℕ) : List (Op p (wires p w u c q n)) :=
  Tick.gates (Packed.rows z) (Physical.emptyEntry p w) n (4*q) A j ops
    (board (Packed.rows z) (Physical.emptyEntry p w) n ops fit A j)

def row (backward : Bool) (a : Phase q × Fin (4*q)) :=
  let gs := forward w n z ops fit (pass a.1) a.2.val
  if backward then daggerBlock gs else gs

theorem row_length (backward : Bool) (a : Phase q × Fin (4*q)) :
    (row w n z ops fit backward a).length ≤ Tick.time p w u c (4*q) q := by
  let dev := Tick.controller (Packed.rows z) (Physical.emptyEntry p w) n (4*q) (pass a.1) a.2.val ops
  have len := dev.length
    (board (Packed.rows z) (Physical.emptyEntry p w) n ops fit (pass a.1) a.2.val) (Header p)
  have paid := (Tick.controller_cost (Packed.rows z) (Physical.emptyEntry p w)
    n (4*q) (pass a.1) a.2.val ops fit).1
  unfold dev at len
  cases backward <;> simp only [row,forward,daggerBlock,Tick.gates,ite_true,Bool.false_eq_true,ite_false,
    List.length_reverse,List.length_map] <;> omega

def batch (backward : Bool) :
    Batch p (wires p w u c q n) (count q) (Tick.time p w u c (4*q) q) where
  rows i := row w n z ops fit backward ((address q).symm i)
  positive := positive _ _ _ _ _ _
  bound _ := row_length _ _ _ _ fit backward _

def fetchPair (a : Phase q) (j : Fin (4*q)) :
    Option (Program p (Register p (wires p w u c q n)) × Program p (Register p (wires p w u c q n))) := do
  let i := address q (a,j)
  let f ← (batch w n z ops fit false).read i
  let b ← (batch w n z ops fit true).read i
  return (f.1,b.1)

def boot (j : Fin (4*q)) := fetchPair w n z ops fit (.inl 0) j
def pre (i : Fin (q+q)) (j : Fin (4*q)) := fetchPair w n z ops fit (.inr (.inl i)) j
def post (i : Fin (q+q)) (j : Fin (4*q)) := fetchPair w n z ops fit (.inr (.inr i)) j

theorem pair_correct (a : Phase q) (j : Fin (4*q)) :
    let gs := forward w n z ops fit (pass a) j.val
    fetchPair w n z ops fit a j = some (block gs,block (daggerBlock gs)) := by
  intro gs
  unfold fetchPair
  dsimp only
  rw [Batch.correct, Batch.correct]
  simp only [batch,Equiv.symm_apply_apply]
  rfl

theorem boot_correct (j : Fin (4*q)) :
    let gs := forward w n z ops fit .boot j.val
    boot w n z ops fit j = some (block gs,block (daggerBlock gs)) :=
  pair_correct w n z ops fit (.inl 0) j

theorem pre_correct (i : Fin (q+q)) (j : Fin (4*q)) :
    let gs := forward w n z ops fit (.pre i.val) j.val
    pre w n z ops fit i j = some (block gs,block (daggerBlock gs)) :=
  pair_correct w n z ops fit (.inr (.inl i)) j

theorem post_correct (i : Fin (q+q)) (j : Fin (4*q)) :
    let gs := forward w n z ops fit (.post i.val) j.val
    post w n z ops fit i j = some (block gs,block (daggerBlock gs)) :=
  pair_correct w n z ops fit (.inr (.inr i)) j

theorem primitive_bound (a : Phase q) (j : Fin (4*q)) (tariff : ℕ) :
    let gs := forward w n z ops fit (pass a) j.val
    blockPhysical tariff gs + blockPhysical tariff (daggerBlock gs) ≤
      2*(Tick.time p w u c (4*q) q + 1) :=
  Tick.both_cost (Packed.rows z) (Physical.emptyEntry p w) n (4*q) (pass a) j.val ops
    (board (Packed.rows z) (Physical.emptyEntry p w) n ops fit (pass a) j.val) fit tariff

end Selector

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader

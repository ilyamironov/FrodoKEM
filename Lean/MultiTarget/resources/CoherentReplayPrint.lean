import CoherentReplayDevice
import RouteEmbedRun
import BitParser

/-! Exact binary parser recovery and explicit storage and ingest charges
for each direction of the controller. No oracle call is spent on replay. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}

open PrivateCoins Assembly MatrixOracle QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route
open UniformGate.Placement (tokens tokens_le)
open Demand.Binary (frontEnd price stride front_bound)

variable {t N : ℕ} [NeZero u] (d : Public p u c) (e : Physical.Entry p w)
    (n b : ℕ) (A : Pass) (i : ℕ) (ops : List (Opcode p))

def programAt (a : Placement d e n b A i ops (N+1)) (backward : Bool) :=
  let gs := gates d e n b A i ops a
  if backward then daggerBlock gs else gs

def bitBound (wire port steps : ℕ) :=
  ((3*wire+6)*(steps+1)) * (23+2*port)

variable (a : Placement d e n b A i ops (N+1)) (backward : Bool)

theorem length (le : ops.length ≤ t) :
    (programAt d e n b A i ops a backward).length ≤ time p w u c b t := by
  have len := (controller d e n b A i ops).length a (Header p)
  have paid := (controller_cost d e n b A i ops le).1
  cases backward <;> simp only [programAt,daggerBlock,gates,ite_true,Bool.false_eq_true,ite_false,
    List.length_reverse,List.length_map] <;> omega

theorem no_lookup (v y : ℕ) : (block (programAt d e n b A i ops a backward)).weighted v y 0 = 0 := by
  have free (ls : List (Local (Header p) (N+1))) :
      (block (ls.map Op.localGate)).weighted v y 0 = 0 := by
    induction ls with
    | nil => rfl
    | cons x xs ih => exact (Nat.zero_add _).trans ih
  cases backward with
  | false => exact free _
  | true =>
    have eq (ls : List (Local (Header p) (N+1))) :
        daggerBlock (ls.map Op.localGate) = (ls.reverse.map Local.dagger).map Op.localGate := by
      rw [daggerBlock,← List.map_reverse,List.map_map,List.map_map]
      rfl
    simp only [programAt,gates,ite_true,eq]
    exact free _

theorem calls (h : Tape p) :
    let g := block (programAt d e n b A i ops a backward)
    g.calls = 0 ∧ (g.lower h).queries = 0 := by
  intro g
  rw [Program.weighted_calls,Shared.Circuit.queries,Program.weighted_lower]
  exact ⟨no_lookup d e n b A i ops a backward _ _,no_lookup d e n b A i ops a backward _ _⟩

theorem serialized (le : ops.length ≤ t) :
    let xs := programAt d e n b A i ops a backward
    let ts := tokens xs
    let bits := Demand.Binary.encode ts
    let g := bitBound N (portWidth p) (time p w u c b t)
    bits.length ≤ g ∧
    frontEnd p N g bits = some (parse N ts, ts.length * price p N g) ∧
    (parse N ts).boot = block xs ∧
    ts.length * price p N g ≤ g * (4 * slot p N g) ∧
    ts.length * slot p N g ≤ g * slot p N g := by
  intro xs ts bits g
  have bytes : bits.length ≤ g := by
    rw [show bits = Demand.Binary.encode ts from rfl,Demand.Binary.encoded_size]
    exact Nat.mul_le_mul_right _ ((tokens_le xs).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (length d e n b A i ops a backward le))))
  obtain ⟨recover,ht,hs⟩ := front_bound N g ts bytes
  exact ⟨bytes,recover,UniformGate.Placement.parsed xs,ht,hs⟩

theorem stream_poly {wire port steps : ℕ → ℕ} (hw : Poly wire) (hp : Poly port) (ht : Poly steps) :
    Poly (fun j => bitBound (wire j) (port j) (steps j)) :=
  ((((Poly.const 3).mul hw).add (Poly.const 6)).mul (ht.add (Poly.const 1))).mul
    ((Poly.const 23).add ((Poly.const 2).mul hp))

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick

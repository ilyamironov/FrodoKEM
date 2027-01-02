import PackedBarrier
import BitStreamAdaptive
import RouteExampleSource

/-! The lower bound survives serialization. Applied to a one-opcode
uniform source with one user and one challenge, the first test alone
dominates the instruction clock and the binary printer running time. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressSupport
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open Rewind PrivateCoins Assembly RewindAmplify MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

open Source Adaptive Readout QuantumChallengeCell QuantumSparseStorage.SlotGates
open Simulation Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit Routed
variable {n q k : ℕ}

theorem instruction_size (g : Op p (w+1)) : 2 ≤ (Assembler.instruction g).length := by
  cases g with
  | localGate g => cases g <;> simp [Assembler.instruction,Assembler.issue]
  | drive s j i => cases s <;> simp [Assembler.instruction,Assembler.issue]
  | _ => simp [Assembler.instruction,Assembler.issue]

theorem tokens (gs : Routed.Ops p w) : 2*gs.length ≤ (Assembler.ins gs).length := by
  induction gs with
  | nil => simp
  | cons g xs ih =>
    rw [Assembler.ins,List.flatMap_cons,List.length_append,←Assembler.ins,List.length_cons]
    have := instruction_size g
    omega

theorem first_block (b : Routed.Pieces p w) (d q : ℕ) (pos : 0 < q) :
    2*(b.read (some 0)).length ≤ (Routed.emit b d q).length := by
  cases q with
  | zero => omega
  | succ q =>
    have lo := tokens (b.read (some 0))
    simp only [Routed.emit,Assembler.emit,Assembler.segments,Routed.listing,
      List.ofFn_succ,List.flatMap_cons,Assembler.segment,Routed.segment,List.length_append,
      Fin.val_zero]
    omega

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

section
variable {users caps work scratch : ℕ → ℕ} [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
    (cx : Address (Derive p) (addressWidth p)) (a : Family p users work)
    (out : BitSparse.Output p users caps work scratch a)
    (pr : Streamed.Printer a (BitSparse.blocks a out)) (l : ℕ)
    (z : Packet p (users l) (caps l)) (T : Table p)

theorem machine_floor (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (ok : ∀ h, BitSparse.LocalChecks cx (Joint.programs a l (caps l) z h T)
      z.1.candidate h T (out l z)) :
    2^(8*p.secBytes)-1 ≤ pr.ticks l ∧
    (2^(8*p.secBytes)-1)*(23+2*portWidth p) ≤ pr.print.time l := by
  have c := (local_floor cx a l (caps l) z T (scratch l) suffix head nonzero (out l z) ok 0).1
  have pos : 0 < probes a l := by
    have le := output_le a l z.1.keys
    rw [head,List.length_cons] at le
    unfold probes
    omega
  have le : 2^(8*p.secBytes)-1 ≤ (words a (BitSparse.blocks a out) l z).length :=
    (Nat.sub_le_iff_le_add.mpr c).trans
      (first_block (BitSparse.blocks a out l z) (depth a l) (probes a l) pos)
  refine ⟨le.trans (pr.fit l z), (Nat.mul_le_mul_right _ le).trans ?_⟩
  rw [← Demand.Binary.encoded_size]
  exact pr.print.length l z

end

def one (p : Profile) : Source.Family p (fun _ => 1) (fun i => i) :=
  Routed.Example.repeated .transform _

def packet {p : Profile} (z : Packet p 1 1) : Packet p 1 1 :=
  ({z.1 with salt := fun _ => Vector.replicate _ 1},z.2)

theorem one_output (p : Profile) (keys : Fin 1 → Pub p) :
    output (one p) 1 keys = [.transform] := by
  rw [output,((one p).generated 1 keys).2]
  rfl

theorem salt_ne (standard : p.variant = .standard) (z : Packet p 1 1)
    (j : Readout.Slot 1 1) : (packet z).1.salt j ≠ Vector.replicate _ 0 := by
  have hp : 0 < p.saltBytes := by
    rcases p with ⟨l,v,g⟩
    change v = _ at standard
    subst v
    cases l <;> cases g <;> decide
  intro h
  have e := congrArg (fun v : Salt p => v[0]'hp) h
  simp [packet] at e

theorem one_floor (cx : Address (Derive p) (addressWidth p)) (standard : p.variant = .standard)
    (z : Packet p 1 1) (T : Table p) (k : ℕ)
    (g : BitSparse.Code p 1 ((one p).uniform.time 1) k)
    (ok : ∀ h, BitSparse.LocalChecks cx (Joint.programs (one p) 1 1 (packet z) h T)
      (packet z).1.candidate h T g) (d : ℕ) :
    2^(8*p.secBytes-1) ≤ (g.read (some 0)).length ∧
    (2^(8*p.secBytes)-1)*(6*portWidth p+2)+1 ≤ blockPhysical d (g.read (some 0)) := by
  obtain ⟨lo,pr⟩ := local_floor cx (one p) 1 1 (packet z) T k [] (one_output p _)
    (salt_ne standard z) g ok d
  have e : 8*p.secBytes = (8*p.secBytes-1)+1 := by
    rcases p with ⟨l,v,t⟩
    cases l <;> cases v <;> cases t <;> decide
  rw [e,pow_succ] at lo
  exact ⟨by omega,pr⟩

end
end Frodo.Security.SeedOnly.UniformGate.AddressSupport

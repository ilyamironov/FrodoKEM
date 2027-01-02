import PackedSupport
import PackedEval
import BitSparseBlocks
import BitRecordResponse

/-! Lower bounds for the universal column obligation on the existing
physical frame. Take a first transform and vary the digest returned for a
public key. A legal target must use the same gate list for every tape. -/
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

theorem primitive_charge (gs : List (Op p w)) (d : ℕ) :
    (support gs).length * (6*portWidth p + 2) + 1 ≤ blockPhysical d gs := by
  induction gs with
  | nil => simp [support,blockPhysical]
  | cons g gs ih =>
    have rate : (names g).length * (6*portWidth p+2) ≤ g.physical d := by
      cases g with
      | localGate t =>
        cases t <;> simp only [names,literals,List.length_cons,List.length_nil,Op.physical,
          Local.gates,localRate] <;> omega
      | _ => simp [names]
    unfold blockPhysical at *
    rw [support,List.flatMap_cons,←support,List.length_append,Nat.add_mul,
      List.map_cons,List.sum_cons]
    omega

def probeKey (m : Field p) (r : Salt p) : Field p ↪ Key p where
  toFun x := .inr (.inl (x,m,r))
  inj' := by intro a b eq; exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))).1

def input (w : ℕ) (a : Key p) : Source.Wires p w :=
  (fun _ => a,(Source.blank p w false).2)

def column (w n : ℕ) (a : Key p) : Physical.Label p w n :=
  Prep.start (Physical.emptyEntry p w)
    (Classical.arbitrary (Field p),input w a,fun _ => none) n

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem empty (w n : ℕ) (a : Key p) : Physical.cost p w n (column w n a) = 0 := by
  simp only [Physical.cost,SparseDB.recordWeight,Function.comp_apply,column,Physical.visible_start,
    SparseDB.right,SparseDB.weight,QuantumSparseStorage.encode_empty]
  rfl

variable (cx : Address (Derive p) (addressWidth p))

theorem column_rename (σ : Equiv.Perm (Key p)) (le : n ≤ 2*q) (w k : ℕ) (a : Key p) :
    (BitSparse.frame cx w q k le).label (column w n (σ a)) =
    rename σ _ ((BitSparse.frame cx w q k le).label (column w n a)) := by
  rw [BitSparse.frame,column,column,Physical.start_label,Physical.start_label]
  rfl

theorem frozen (d : Packed.Public p q k) (ops : List (Opcode p)) [NeZero q]
    (y : Packed.Decision p w q) :
    Packed.run d ops (.inr y) = y := by
  induction ops with
  | nil => rfl
  | cons op ops ih => exact ih

theorem first (d : Packed.Public p q k) (ops : List (Opcode p)) [NeZero q]
    (x : Physical.Label p w n) :
    Packed.select d (.transform::ops) (some 0) x = .transform := by
  exact frozen d ops .transform

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap] (z : Packet p (users l) cap)
    (T : Table p)

def constant (x : Field p) : Tape p := fun _ => x

theorem one_test (suffix : List (Opcode p)) (head : output a l z.1.keys = .transform::suffix)
    (nonzero : ∀ j, z.1.salt j ≠ Vector.replicate _ 0)
    (j : Readout.Slot (users l) cap) (e d : Field p) (n : ℕ) :
    Control.Structural.test z.1.candidate (Joint.programs a l cap z (constant d) T).tree n
      (some 0) (column (work l) n (probeKey (z.1.candidate j) (z.1.salt j) e)) ↔ e = d := by
  rw [← Packed.checked_iff]
  unfold Packed.checked
  rw [head,first]
  let v := Stage.context z (constant d) T
  change result v z.1.candidate _ _ .transform = true ↔ _
  rw [result,column,Physical.visible_start,evaluate]
  rw [mark,List.any_eq_true]
  have pk (i : Fin (users l)) : v.pk i = d := rfl
  have salt (i : Readout.Slot (users l) cap) : v.salt i = z.1.salt i := rfl
  constructor
  · rintro ⟨i,_,hi⟩
    rw [matchAt,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,pk,salt] at hi
    rcases hi with h|h
    · exact (Prod.mk.inj (Option.some.inj h)).1
    · exact (nonzero i (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1.symm).elim
  · rintro rfl
    refine ⟨j,all_slots _,?_⟩
    rw [matchAt,Bool.or_eq_true,decide_eq_true_eq,pk,salt]
    exact Or.inl rfl

end
end Frodo.Security.SeedOnly.UniformGate.AddressSupport

import MatHeaderDecode
import PhysPlan

/-! The dedicated scratch bank lies after the database and history,
before the final answer wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
abbrev spare (p : Profile) := Translate.spill p + 3

def bank (p : Profile) (w a q : ℕ) :
    Scratch (Translate.spill p) (extra p w a (2*q) 0 (spare p)+1) where
  toFun i := Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
    (Fin.natAdd (tableWidth p a (2*q)) (Fin.natAdd (0*entryWidth p w) i))))
  inj' := by intro i j eq; simpa using eq

theorem start (cx : Address (Derive p) a) (q : ℕ) (m₀ : Field p)
    (h : Tape p) (T : Table p) (xs : List (Cmd p w)) :
    prepared (gate h T (block (ops (bank p w a q) xs))) (initial p _) =
    (flat w cx (2*q) (spare p) m₀).pack (Branch.put m₀
      (emptyInit (prepared (total T xs) (Source.blank p w false)))) := by
  let j := bank p w a q
  let r : Bits (extra p w a (2*q) 0 (spare p)+1) := fun _ => false
  have hs := (ops_ok j h T r (fun _ => rfl) xs).column (route_injective p w r)
    (Source.blank p w false)
  have z : route r (Source.blank p w false) = initial p _ := by
    rw [route,blank_reorder]
    exact (Suffix.initial_eq p (Translate.width p w) _).symm
  rw [z] at hs
  refine hs.trans ?_
  refine Eq.trans ?_ (pack_empty (Z:=Wires p w) (X:=Derive p) (R:=Seed p)
    (flat w cx (2*q) (spare p) m₀) m₀ _).symm
  apply Finset.sum_congr rfl
  intro z _
  rw [flat_label,aux_zero]
  rfl

def listing (p : Profile) (a q : ℕ) (xs : List (Cmd p w)) (i : Option (Fin (w+1))) :
    Assembler.Listing p (size p w a q (spare p)) where
  boot := ops (bank p w a q) xs
  probes := List.replicate q ⟨[], [], [], Fin.last _⟩
  tail := match i with
    | some j => decision p (extra p w a (2*q) 0 (spare p)) j
    | none => []
  signal := Fin.last _

theorem token_bound (p : Profile) (a q : ℕ) (xs : List (Cmd p w)) (i : Option (Fin (w+1))) :
    (Assembler.emit (listing p a q xs i)).length ≤
      (3 * size p w a q (spare p) + 6) * ((17*Translate.spill p+15)*xs.length + q + 3) := by
  apply (Assembler.emit_le _).trans
  apply Nat.mul_le_mul_left
  have h := ops_size (bank p w a q) xs
  cases i <;> simp only [Assembler.size,listing,List.map_replicate,Segment.size,
    List.length_nil,List.sum_replicate,smul_eq_mul]
  · omega
  · rename_i v
    erw [decision_length p (extra p w a (2*q) 0 (spare p)) v]
    omega

theorem work_all (xs : List (Cmd p w)) (T : Table p) (v : State (Wires p w)) :
    applyAll (emptyInit (X:=Derive p) (Y:=Seed p) v)
      (xs.map (fun x => Ports.work (meaning T x))) =
        emptyInit (total T xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons cmd xs ih =>
    erw [List.map_cons,applyAll,work_empty,ih]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate

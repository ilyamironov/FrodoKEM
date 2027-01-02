import PackedPrintComplete
import PackedShadowStart

/-! The physical source blank is a constant header followed by zero
banks. Indexing its X operations requires no access to the packet or
to the variable width, even when the challenge count changes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

theorem split_range (n k : ℕ) :
    List.finRange (n+k) = (List.finRange n).map (Fin.castAdd k) ++
      (List.finRange k).map (Fin.natAdd n) := by
  rw [List.finRange,List.ofFn_add,List.finRange,List.finRange,List.map_ofFn,List.map_ofFn]
  rfl

theorem padded (b : Bits n) (k : ℕ) :
    (List.finRange (n+k)).filter (concat (b,fun _ => false)) =
      ((List.finRange n).filter b).map (Fin.castAdd k) := by
  rw [split_range,List.filter_append,List.filter_map,List.filter_map]
  have l : concat (b,fun _ : Fin k => false) ∘ Fin.castAdd k = b := funext (low _ _)
  have r : concat (b,fun _ : Fin k => false) ∘ Fin.natAdd n =
      (fun _ => false) := funext (high _ _)
  simp [l,r]

def setBits (p : Profile) :=
  (List.finRange (portWidth p)).filter (portCode p (initial p 0).1)

def wire (z : Packet p u c) (w : ℕ) (i : Fin (portWidth p)) : Fin (width z w+1) :=
  Fin.castAdd (fields p u+tmp z w+1) (Fin.castAdd w i)

theorem positions_eq (z : Packet p u c) (w : ℕ) :
    positions z w = (setBits p).map (wire z w) := by
  change (List.finRange (_+_)).filter
    (concat (concat (portCode p (initial p 0).1,fun _ : Fin w => false),
      fun _ : Fin (fields p u+tmp z w+1) => false)) = _
  rw [padded,padded,List.map_map]
  rfl

def constantBoot (p : Profile) := flips p ((setBits p).map Fin.castSucc)

theorem boot_words (z : Packet p u c) (w : ℕ) :
    ins (boot z w) = ins (constantBoot p) := by
  rw [boot,positions_eq,constantBoot,flips,flips,← List.map_reverse,
    ← List.map_reverse,List.map_map,List.map_map]
  generalize (setBits p).reverse = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,ins,List.flatMap_cons,ins,List.flatMap_cons,← ins,← ins,ih]
    rfl

theorem count (p : Profile) : (setBits p).length ≤ portWidth p :=
  (List.length_filter_le _ _).trans (List.length_finRange.le)

theorem boot_length (z : Packet p u c) (w : ℕ) :
    (boot z w).length = (setBits p).length := by
  simp only [boot,positions_eq,flips,List.length_map,List.length_reverse]

def tokenCap (p : Profile) := portWidth p * (portWidth p + 3)

theorem boot_tokens (p : Profile) : (ins (constantBoot p)).length ≤ tokenCap p := by
  have bound (xs : List (Fin (portWidth p))) :
      (ins (flips p (xs.map Fin.castSucc))).length ≤ xs.length * (portWidth p+3) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih =>
      rw [List.map_cons,flips,List.reverse_cons,List.map_append,ins,List.flatMap_append,
        List.length_append,List.length_cons,Nat.succ_mul]
      apply Nat.add_le_add ih
      simp only [List.map_cons,List.map_nil, List.flatMap_cons, List.flatMap_nil,
        Assembler.instruction,Assembler.issue,Assembler.move,List.length_append,List.length_cons,
        List.length_nil,List.length_replicate,Fin.val_zero,Fin.val_castSucc]
      omega
  exact (bound _).trans (Nat.mul_le_mul_right _ (count p))

theorem boot_primitives (z : Packet p u c) (w d : ℕ) :
    blockPhysical d (boot z w) = (setBits p).length+1 ∧ (block (boot z w)).calls = 0 := by
  rw [boot,positions_eq]
  simpa only [List.length_map] using flips_price p d ((setBits p).map (wire z w))

variable {U C W : ℕ → ℕ} {d : ℕ} {Γ : Scope}

def start (p : Profile) (W : ℕ → ℕ) :
    At p U C d Γ (fun i z _ => ins (boot z (W i))) :=
  (Layer.fixed (ins (constantBoot p))).congr (fun _ _ _ _ => (boot_words _ _).symm)

theorem start_cost (i R : ℕ) :
    (start (U:=U) (C:=C) (d:=d) (Γ:=Γ) p W).meter i R ≤ Layer.fixedCost p (tokenCap p) := by
  refine (Layer.fixed_meter (u:=U) (c:=C) (d:=d) (Γ:=Γ) (ins (constantBoot p)) i R).le.trans ?_
  have := boot_tokens p
  unfold Layer.fixedCost
  gcongr

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print

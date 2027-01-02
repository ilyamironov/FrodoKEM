import RoutePackedSeed

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open HeaderGate MatrixOracle.Fetch Source.Translate
open Figure5LimitedEncoding (bits)
open private Cell.Bank.local_price from StructPortPrice

/-! Only the fixed source port and its spill participate in this exchange.
Every query, workspace, record, and database bit is excluded from the
enumeration. The bound keeps the full exponential factor visible. -/
abbrev localSize (a : ℕ) := a+1+(a+3)
def pad (x : Register p a) (c : Bool) : Register p (localSize a) :=
  pack (fun _ => false) x (fun _ => c)

def flipControl (p : Profile) (a : ℕ) : List (Op p (localSize a)) :=
  [.localGate (.x (work a (a+3) (0 : Fin 1)))]

variable (h : Tape p) (T : Table p)

theorem flips (x : Register p a) (c : Bool) :
    Pull h T (flipControl p a) (pad x c) (pad x (!c)) := by
  intro ψ
  change ψ (x.1,Local.flip (work a (a+3) (0 : Fin 1))
    (packed x.2 (fun _ => !c) (fun _ => false))) = _
  have aux : put (fun _ : Fin 1 => !c) 0 true = fun _ => c := by
    funext i; rw [Subsingleton.elim i 0, put_here]; simp
  have eq (v : Bits (localSize a)) (i : Fin (localSize a)) :
      Local.flip i v = put v i true := by simp [Local.flip,put]
  rw [eq,packed_put,aux]; rfl

variable {I : Type} (f g : I → Register p a)
def swaps (l : List I) :=
  l.flatMap (fun i => move (.refl _) (f i) (g i) (0 : Fin 1))

def exchange (l : List I) : List (Op p (localSize a)) :=
  flipControl p a ++ HeaderGate.physical (swaps f g l) ++ flipControl p a

theorem swaps_ok (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ i j, f i ≠ g j) (l : List I) (nd : l.Nodup) (i : I) (c : Bool)
    (fresh : c = true → i ∉ l) :
    Runs (swaps f g l) (pad (if c then g i else f i) true)
      (pad (if c || decide (i ∈ l) then g i else f i) true) := by
  induction l generalizing c with
  | nil => simp [swaps]; exact stay _
  | cons j l ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have one (z : Register p a) :
        Runs (move (.refl _) (f j) (g j) (0 : Fin 1)) (pad z true)
          (pad (Equiv.swap (f j) (g j) z) true) :=
      move_run (.refl _) _ (fun _ => rfl) z _ _ (fun _ => true) 0
    rw [swaps,List.flatMap_cons,← swaps]
    cases c with
    | true =>
      have e : i ≠ j := fun h => fresh rfl (by simp [h])
      have b := one (g i)
      rw [Equiv.swap_apply_of_ne_of_ne (sep j i).symm (hg.ne e)] at b
      exact b.join (ih tail true (fun _ he => fresh rfl (List.mem_cons_of_mem _ he)))
    | false =>
      by_cases e : i = j
      · subst j
        have b := one (f i)
        rw [Equiv.swap_apply_left] at b
        simpa using b.join (ih tail true (fun _ => ne))
      · have b := one (f i)
        rw [Equiv.swap_apply_of_ne_of_ne (hf.ne e) (sep i j)] at b
        simpa [e] using b.join (ih tail false (by simp))

theorem exchanged (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ i j, f i ≠ g j) (l : List I) (nd : l.Nodup) (i : I) (mem : i ∈ l) :
    Pull h T (exchange f g l) (pad (f i) false) (pad (g i) false) := by
  have run := swaps_ok f g hf hg sep l nd i false (by simp)
  simp only [Bool.false_eq_true,ite_false,decide_eq_true mem,Bool.or_true,ite_true] at run
  have middle : Pull h T (HeaderGate.physical (swaps f g l)) (pad (f i) true) (pad (g i) true) := by
    intro ψ
    rw [physical_eval]; exact run.pull _
  exact ((flips h T (f i) false).next middle).next (flips h T (g i) true)

theorem exchange_bound (l : List I) (t : ℕ) :
    (exchange f g l).length ≤ l.length*(17*a+15)+2 ∧
    blockPhysical t (exchange f g l) ≤ l.length*(17*a+15)*localRate (portWidth p)+3 := by
  have len : (swaps f g l).length ≤ l.length*(17*a+15) := by
    induction l with
    | nil => simp [swaps]
    | cons i l ih =>
      rw [swaps,List.flatMap_cons,← swaps,List.length_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
      exact Nat.add_le_add ih (move_bound ..)
  have priced := Cell.Bank.local_price (p:=p) t ((swaps f g l).map Atom.lower)
  rw [List.length_map] at priced
  have lim := priced.trans (Nat.mul_le_mul_right _ len)
  have actual : ((HeaderGate.physical (swaps f g l)).map (Op.physical t)).sum ≤
      l.length*(17*a+15)*localRate (portWidth p) := by
    simpa only [HeaderGate.physical, Cell.gates, List.map_map, Function.comp_def] using lim
  have one : ((flipControl p a).map (Op.physical t)).sum = 1 := rfl
  have two : (flipControl p a).length = 1 := rfl
  have same : (HeaderGate.physical (swaps f g l)).length = (swaps f g l).length := List.length_map _
  simp only [exchange,List.length_append,blockPhysical,List.map_append,List.sum_append,one,two,same]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed

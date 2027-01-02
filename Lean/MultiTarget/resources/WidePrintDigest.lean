import WidePrintRows
import WidePrintLaunch
import WideBoot

/-! Initialization with an actual per-user digest bank on the wide layout.
The left and right work regions can vary independently of the user count.
The same generator emits exactly these placed operations for all packets. -/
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
open BitSparse.Project (onBank shift)
open UniformCircuit.Routine.Streaming.Box (Unary)
open StructPort.Route

theorem twice {m a b : ℕ} (f : Fin m ↪ Fin (a+1)) (g : Fin n ↪ Fin m)
    (j : Fin n ↪ Fin (b+1)) (e : ∀ i, (f (g i)).val = (j i).val) (xs : List (Op p n)) :
    ins (Placement.lift f (Placement.lift g xs)) = ins (Placement.lift j xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : Assembler.instruction (Placement.op f (Placement.op g x)) =
        Assembler.instruction (Placement.op j x) := by
      cases x with
      | localGate t =>
        cases t <;> simp only [Placement.op,Placement.wire,Assembler.instruction,Assembler.issue,
          Assembler.move,Fin.val_zero,e]
      | drive s =>
        cases s <;> simp only [Placement.op,Assembler.instruction,Assembler.issue,
          Assembler.move,Fin.val_zero,e]
      | tap =>
        simp only [Placement.op,Assembler.instruction,Assembler.issue,Assembler.move,Fin.val_zero,e]
      | shared | privateHash => rfl
    simp only [ins,Placement.lift,List.map_cons,List.flatMap_cons,step] at ih ⊢
    rw [ih]

abbrev region (p : Profile) (u w k : ℕ) := w + (fields p u + k) + 1

def init (z : Packet p u c) (w k : ℕ) : Ops p (Wide.span p (region p u w k)) :=
  Wide.start (onBank (w:=fields p u+k) w (BitRecord.Reply.Digest.Rows.code z.1.keys k))

theorem init_words (z : Packet p u c) (w k : ℕ) :
    ins (init z w k) = ins (constantBoot p) ++ ins (pre z w) := by
  rw [init,Wide.start,ins_append,Wide.prefix_words,pre_words,← bank_eq z (raw p w) k]
  refine congrArg (ins (constantBoot p) ++ ·) (twice _ _ _ ?_ _)
  intro i
  change portWidth p + (w + i.val) = (portWidth p+w) + i.val
  exact (Nat.add_assoc _ _ _).symm

def loaded (z : Packet p u c) (w k : ℕ) (h : Tape p) (T : Table p) : Register p (region p u w k) :=
  Fetch.view p w (fields p u+k) (fun _ => false,
    Fetch.view p (fields p u) k (BitRecord.Reply.Digest.bank z.1.keys h T,initial p _))

theorem init_run (z : Packet p u c) (w k : ℕ) (h : Tape p) (T : Table p) :
    prepared (Assembly.gate h T (block (init z w k))) (initial p _) =
      Loader.vector (Wide.store (loaded z w k h T)) := by
  refine Wide.start_ok h T _ _ rfl ?_
  have act := (BitSparse.Project.pull (fun _ : Fin w => false)
    (BitRecord.Reply.Digest.Rows.loaded z.1.keys h T k)).start
  have empty : Fetch.view p w (fields p u+k) (fun _ => false,initial p _) = initial p _ := by
    refine Prod.ext rfl ?_
    change concat (fun _ : Fin w => false,fun _ : Fin (fields p u+k+1) => false) = _
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; exact low _ _ _
    · intro j; exact high _ _ _
  erw [empty] at act
  exact act

def operationPrice (p : Profile) (u q : ℕ) :=
  portWidth p + u*(fieldWidth p + (2*localRate (portWidth p) + 4) +
    2*queryWork q (Figure5LimitedEncoding.bits p)) + 1

theorem init_cost (z : Packet p u c) (w k q : ℕ) :
    (block (init z w k)).calls = 2*u ∧
    (init z w k).length ≤ portWidth p + u*(fieldWidth p+8) ∧
    blockPhysical q (init z w k) ≤ operationPrice p u q := by
  obtain ⟨len,price,free⟩ := Wide.prefix_price p (region p u w k) q
  unfold init Wide.start onBank
  refine ⟨?_,?_,?_⟩
  · rw [Program.weighted_calls,Placement.cat_calls,Placement.weighted_lift,
      Placement.weighted_lift,← Program.weighted_calls,← Program.weighted_calls,
      free,BitRecord.Reply.Digest.Rows.calls,zero_add]
  · rw [List.length_append,Placement.length_lift,Placement.length_lift,
      BitRecord.Reply.Digest.Rows.size]
    exact Nat.add_le_add_right len _
  · have h := BitRecord.Reply.Digest.Rows.price z.1.keys k q
    have c (xs ys : Ops p (Wide.span p (region p u w k))) :
        blockPhysical q (xs++ys) + 1 = blockPhysical q xs + blockPhysical q ys := by
      simp only [blockPhysical,List.map_append,List.sum_append]
      omega
    apply Nat.le_of_succ_le_succ
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,c,Placement.physical_lift,Placement.physical_lift]
    exact (Nat.add_le_add price h).trans (by unfold operationPrice;rw [Nat.add_assoc];exact le_of_eq (by ac_rfl))

variable {U C W K : ℕ → ℕ} {d : ℕ} {Γ : Scope}

def build (p : Profile) (a : Unary W) (b : Unary U) (K : ℕ → ℕ) :
    At p U C d Γ (fun n z _ => ins (init z (W n) (K n))) :=
  ((Layer.fixed (ins (constantBoot p))).append (bank p a b)).congr
    (fun _ _ _ _ => (init_words _ _ _).symm)

def bill (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  Layer.fixedCost p (tokenCap p) + bankPrice p a b i R

theorem build_cost (a : Unary W) (b : Unary U) (i R : ℕ) :
    (build (C:=C) (d:=d) (Γ:=Γ) p a b K).meter i R ≤ bill p a b i R := by
  have h := start_cost (p:=p) (U:=U) (C:=C) (W:=W) (d:=d) (Γ:=Γ) i R
  exact combine h (bank_cost (C:=C) (d:=d) (Γ:=Γ) (p:=p) a b i R)

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print

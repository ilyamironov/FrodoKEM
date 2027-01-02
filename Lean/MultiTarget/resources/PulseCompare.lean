import PulseStore
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {u c : ℕ}

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u] (z : Packet p u c)
open Physical Physical.Suffix QuantumSparseStorage.SlotGates
open Hardware NormalForm.BitCircuit QuantumSparseStorage.Reversible
namespace Store

def extraBits (p : Profile) (q : ℕ) := 3 * price p q + 2
def extraGates (p : Profile) (q : ℕ) := 78 * price p q
variable (a : Payload p) (w q k : ℕ) (hk : extraBits p q ≤ k)

theorem room (hk : extraBits p q ≤ k) : 3 * layerCost (check q a) + 2 ≤ rawWidth p w q k + 3 :=
  (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (check_cost a)) _).trans
    (hk.trans ((raw_le p w q k).trans (Nat.le_add_right _ _)))

private def extendFin {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨Fin.castLE h, fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)⟩

private def flagWires {A : Type} (F : Unit → Expr A) (idx : A ↪ Fin n)
    (h : 3 * layerCost F + 2 ≤ n + 3) : Wiring A Unit (Room0 F) (reserve n) where
  src := Stage.down (n + 3) (Stage.down 1 idx)
  dst := Stage.point (Detect.flag n)
  tmp := Stage.up (n + 1)
    (extendFin h)
  apart := by
    intro j i
    exact (Stage.down (n+3) (.refl (Fin (n+1)))).injective.ne
      (Physical.Suffix.ne (idx i) (0 : Fin 1))
  away := fun _ _ => Physical.Suffix.ne _ _
  far := fun _ _ => Physical.Suffix.ne _ _

def wire (hk : extraBits p q ≤ k) :
    Wiring (Point p q) Unit (Room0 (check q a)) (reserve (rawWidth p w q k)) :=
  flagWires (check q a) (pick p w q k) (room a w q k hk)

private def flagProgram (p : Profile) {A : Type} (F : Unit → Expr A) (idx : A ↪ Fin n)
    (h : 3 * layerCost F + 2 ≤ n + 3) : Pad p n :=
  (single F).emit (flagWires F idx h) (Header p)

def compare (hk : extraBits p q ≤ k) : Pad p (rawWidth p w q k) :=
  flagProgram p (check q a) (pick p w q k) (room a w q k hk)

include hk in
theorem compare_le : (compare a w q k hk).length ≤ extraGates p q :=
  ((single (check q a)).length (wire a w q k hk) _).trans (Nat.mul_le_mul_left 78 (check_cost a))

private theorem one_flag {A : Type} (F : Unit → Expr A) (idx : A ↪ Fin n)
    (h : 3 * layerCost F + 2 ≤ n + 3) (X : Register p n)
    (v : A → Bool) (input : X.2 ∘ idx = v)
    (b : Bool) (bit : Hardware.eval F v () = b) (s) :
    exec (flagProgram p F idx h) s (signal b X) =
      s (Detect.extend X) := by
  let f := flagWires F idx h
  have dst : f.dst () = Detect.flag n := rfl
  have clean : ∀ j, (Detect.extend X).2 (f.tmp j) = false := by
    intro j
    simp only [f,flagWires,Stage.up_eq,Detect.extend,Physical.Suffix.append,high]
  have src : (Detect.extend X).2 ∘ f.src = v := by
    rw [← input]
    funext j
    simp only [Function.comp_apply,f,flagWires,Stage.down_eq,Detect.extend,Physical.Suffix.append,low]
  have eq := (single F).ok f (Detect.extend X) clean s
  rw [Stage.add_single,dst,src,bit,signal_eq] at eq
  exact eq

private theorem flag_marks {A B : Type} (F : Unit → Expr A) (idx : A ↪ Fin n)
    (h : 3 * layerCost F + 2 ≤ n + 3) (frame : B → Register p n)
    (v : B → A → Bool) (input : ∀ x, (frame x).2 ∘ idx = v x)
    (b : B → Bool) (bit : ∀ x, Hardware.eval F (v x) () = b x) :
    Marks frame b (flagProgram p F idx h) :=
  fun x => one_flag F idx h (frame x) (v x) (input x) (b x) (bit x)

include hk in
theorem compare_ok (h : Tape p) (T : Table p) :
    Marks (rawFrame h T w q k) (fun x => decide (payload h T x = a)) (compare a w q k hk) :=
  flag_marks (p:=p) (n:=rawWidth p w q k) (A:=Point p q) (B:=Label p w (2*q))
    (check q a) (pick p w q k) (room a w q k hk) (rawFrame h T w q k)
    (fun x => packed q (payload h T x)) (picked (k:=k) h T)
    (fun x => decide (payload h T x = a)) (fun x => check_ok (q:=q) a (payload h T x))

end Store
end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint

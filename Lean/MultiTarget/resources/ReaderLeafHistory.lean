import ReaderFlatten
import MatHeaderBank

/-! Indexing a variable-length history exchange. The reverse ladder
must reverse the groups without reversing the gates within a group.
Each conditional CX is controlled by the corresponding record bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Physical.HeaderGate
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 8500

structure Ops (T : Type) where
  x : T
  cx : T
  ccx : T

variable {T : Type} (op : Ops T) {a m k : ℕ}

def emit (f : Fin m → ℕ) : Atom Unit m → Instruction T
  | .read _ i => (f i,0,0,op.x)
  | .swap _ _ i => (f i,f i,0,op.cx)
  | .cx i j => (f i,f j,0,op.cx)
  | .ccx i j k => (f i,f j,f k,op.ccx)

def control (e s i : ℕ) := if 0 < i then s+(i-1) else e

def step (e r s i : ℕ) (b : Bool) : List (Instruction T) :=
  [(control e s i,r+i,s+i,op.ccx)] ++ (if b then [] else [(control e s i,s+i,0,op.cx)])

def line (n : ℕ) (v : ℕ → List (Instruction T)) :=
  (List.ofFn fun i : Fin n => v i.val).flatten

def forward (n e r s : ℕ) (y : ℕ → Bool) :=
  line n fun i => step op e r s i (y i)

def backward (n e r s : ℕ) (y : ℕ → Bool) :=
  (line n fun i => (step op e r s i (y i)).reverse).reverse

def ladderList (n e r s t : ℕ) (y : ℕ → Bool) :=
  forward op n e r s y ++ [(control e s n,t,0,op.cx)] ++ backward op n e r s y

def test (n r s : ℕ) (y : ℕ → Bool) :=
  [(s+n,0,0,op.x)] ++ ladderList op n (s+n) r s (s+(n+1)) y ++ [(s+n,0,0,op.x)]

def fanList (n r s : ℕ) (y : ℕ → Bool) : List (Instruction T) :=
  line n fun i => if y i then [(s+(n+2),r+i,0,op.cx)] else []

def exchange (n r s t : ℕ) (y : ℕ → Bool) :=
  let v := test op n r s (fun _ => false) ++ test op n r s y
  let c := [(t,s+(n+1),s+(n+2),op.ccx)]
  v ++ c ++ [(s+(n+2),s+(n+2),0,op.cx)] ++ fanList op n r s y ++ c ++ v

theorem control_succ (e s i : ℕ) :
    control e s (i+1) = control s (s+1) i := by
  unfold control
  split_ifs <;> omega

theorem line_succ (n : ℕ) (v : ℕ → List (Instruction T)) :
    line (n+1) v = v 0 ++ line n (fun i => v (i+1)) := by
  unfold line
  rw [List.ofFn_succ,List.flatten_cons]
  rfl

theorem step_succ (e r s i : ℕ) (b : Bool) :
    step op e r s (i+1) b = step op s (r+1) (s+1) i b := by
  rw [step,step,control_succ,show r+(i+1) = r+1+i by omega,show s+(i+1) = s+1+i by omega]

theorem ladderList_succ (n e r s t : ℕ) (y : ℕ → Bool) :
    ladderList op (n+1) e r s t y =
      step op e r s 0 (y 0) ++ ladderList op n s (r+1) (s+1) t (fun i => y (i+1)) ++
      step op e r s 0 (y 0) := by
  unfold ladderList forward backward
  simp only [line_succ,step_succ,control_succ,List.reverse_append,List.reverse_reverse,
    List.append_assoc]

theorem ladder_eq (p : Fin m → ℕ) (f g : Fin a → Fin m) (e t : Fin m) (r s : ℕ)
    (fr : ∀ i, p (f i) = r+i.val) (gs : ∀ i, p (g i) = s+i.val) (y : ℕ → Bool) :
    (ladder Unit f g e t (fun i => y i.val)).map (emit op p) =
      ladderList op a (p e) r s (p t) y := by
  induction a generalizing e r s y with
  | zero => rfl
  | succ a ih =>
    rw [ladder,List.map_append,List.map_append,ladderList_succ]
    have head : (check Unit e (f 0) (g 0) (y 0)).map (emit op p) = step op (p e) r s 0 (y 0) := by
      cases h : y 0 <;> simp [check,emit,step,control,fr,gs]
    erw [head]
    have z := ih (f ∘ Fin.succ) (g ∘ Fin.succ) (g 0) (r+1) (s+1)
      (fun i => by simp [fr];omega) (fun i => by simp [gs];omega) (fun i => y (i+1))
    rw [show p (g 0) = s from gs 0] at z
    erw [z]

theorem fan_eq (p : Fin m → ℕ) (f : Fin a → Fin m) (e : Fin m) (r : ℕ)
    (fr : ∀ i, p (f i) = r+i.val) (y : ℕ → Bool) :
    (fan Unit f e (fun _ => false) (fun i => y i.val)).map (emit op p) =
      line a (fun i => if y i then [(p e,r+i,0,op.cx)] else []) := by
  induction a generalizing r y with
  | zero => rfl
  | succ a ih =>
    rw [fan,List.map_append,line_succ]
    have z := ih (f ∘ Fin.succ) (r+1) (fun i => by simp [fr];omega) (fun i => y (i+1))
    erw [z]
    have eq : (fun i => if y (i+1) then [(p e,r+1+i,0,op.cx)] else []) =
        (fun i => if y (i+1) then [(p e,r+(i+1),0,op.cx)] else []) := by
      funext i
      rw [show r+1+i = r+(i+1) by omega]
    rw [eq]
    cases h : y 0 <;> simp [h,fr,emit]

theorem exchange_eq (p : Fin ((a+1)+k) → ℕ) (j : Scratch a k) (i : Fin 1) (r s t : ℕ)
    (fr : ∀ x, p (address 1 k x) = r+x.val)
    (gs : ∀ x, p (slot 1 j x) = s+x.val)
    (live : p (work a k i) = t) (y : ℕ → Bool) :
    (move j ((),fun _ => false) ((),fun x => y x.val) i).map (emit op p) =
      exchange op a r s t y := by
  have mark (b : ℕ → Bool) : (matchFrame (address 1 k) (slot 1 j ∘ level)
      (slot 1 j (enable a)) (slot 1 j (flag a)) ((),fun x => b x.val)).map (emit op p) =
      test op a r s b := by
    erw [matchFrame,List.map_append,List.map_append,ladder_eq op p _ _ _ _ r s fr
      (fun x => gs (level x)) b]
    simp [test,emit,gs,enable,flag]
  have turn := fan_eq op p (address 1 k) (slot 1 j (drive a)) r fr y
  rw [show p (slot 1 j (drive a)) = s+(a+2) from gs _] at turn
  unfold move Pins.exchange Pins.mark
  simp only [slots,List.map_append]
  erw [mark (fun _ => false),mark y,turn]
  simp [exchange,fanList,emit,gs,live,flag,drive]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History

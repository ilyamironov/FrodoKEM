import UniformSourceCost

/-! Factor every instruction of the measured program into an action
and a deterministic update of its classical state. The latter uses the
current reply only, with no enumeration of full measurement histories. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

abbrev Reply (p : Profile) := Bool × Bits (replyWidth p)

def idle (p : Profile) : Reply p := (false,fun _ => false)

def stateEquiv (p : Profile) (w u : ℕ) :
    Cursors p w u ≃ Fin (w+1) × Fin (w+1) × Fin (w+1) × Fin u ×
      Bits (replyWidth p) × Bool × (Position p → Bool) where
  toFun r := (r.target,r.left,r.right,r.user,r.reply,r.skip,r.latch)
  invFun z := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance stateFinite (p : Profile) (w u : ℕ) : Fintype (Cursors p w u) :=
  Fintype.ofEquiv _ (stateEquiv p w u).symm

def localCard (p : Profile) :=
  Fintype.card (Bits (replyWidth p) × Bool × (Position p → Bool))

theorem state_card (p : Profile) (w u : ℕ) :
    Fintype.card (Cursors p w u) = (w+1)^3 * u * localCard p := by
  rw [Fintype.card_congr (stateEquiv p w u)]
  unfold localCard
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

variable [NeZero u]

def updateState (op : Opcode p) (r : Cursors p w u) (y : Reply p) : Cursors p w u :=
  if r.skip then {r with skip := false} else
  match op with
  | .home => {r with target := 0, left := 0, right := 0, user := 0}
  | .target => {r with target := r.target + 1}
  | .left => {r with left := r.left + 1}
  | .right => {r with right := r.right + 1}
  | .user => {r with user := r.user + 1}
  | .observe => {r with skip := !y.1}
  | .challenge | .decap _ | .submit => {r with reply := y.2}
  | .flipBit pos => {r with latch := Function.update r.latch pos (!(r.latch pos))}
  | .clear => {r with latch := fun _ => false}
  | _ => r

/-- Keep the operation itself separate from the state update. In
particular a skipped command never evaluates its oracle action. -/
def issue (T : Table p) (r : Cursors p w u) (op : Opcode p)
    (k : Reply p → Act p w u) : Act p w u :=
  if r.skip then k (idle p) else
  match op with
  | .x => .gate (localGate (.x r.target)) (k (idle p))
  | .cx => .gate (localGate (.cx r.left r.target)) (k (idle p))
  | .ccx => .gate (localGate (.ccx r.left r.right r.target)) (k (idle p))
  | .had => .gate (localGate (.had r.target)) (k (idle p))
  | .t => .gate (localGate (.t r.target)) (k (idle p))
  | .tdg => .gate (localGate (.tdg r.target)) (k (idle p))
  | .read v => .gate (localGate (.read v r.target)) (k (idle p))
  | .swap v v' => .gate (localGate (.swap v v' r.target)) (k (idle p))
  | .expand => .gate ((shared p w).run T) (k (idle p))
  | .transform => .layer (lane p w) (k (idle p))
  | .observe => .observe (fun z => blank p w (z.2.2.2 r.target))
      (fun z => k (z.2.2.2 0,(idle p).2))
  | .challenge => .challenge r.user (fun z => k (false,challengeBits z))
  | .decap ct => .decap r.user ct (fun z => k (false,decapBits z))
  | .submit => .decap r.user (ciphertext r.latch) (fun z => k (false,decapBits z))
  | .load i => if r.reply i then .gate (localGate (.x r.target)) (k (idle p)) else k (idle p)
  | _ => k (idle p)

theorem step_factor (T : Table p) (r : Cursors p w u) (op : Opcode p)
    (k : Cursors p w u → Act p w u) :
    issue T r op (fun y => k (updateState op r y)) =
      if r.skip then k {r with skip := false} else step T r k op := by
  by_cases h : r.skip
  · simp only [issue,updateState,ite_eq_left h]
  · cases op <;> simp only [issue,updateState,ite_eq_right h,step]

def drive (T : Table p) : List (Opcode p) → Cursors p w u → Act p w u
  | [], r => .done (Finset.univ.filter fun z => z.2.2.2 r.target)
  | op :: xs, r => issue T r op (fun y => drive T xs (updateState op r y))

theorem drive_eq (T : Table p) (xs : List (Opcode p)) :
    drive (w:=w) (u:=u) T xs = run T xs := by
  induction xs with
  | nil => rfl
  | cons op xs ih =>
    funext r
    rw [drive,ih,step_factor,run]

end
end Frodo.Security.SeedOnly.UniformGate.Source

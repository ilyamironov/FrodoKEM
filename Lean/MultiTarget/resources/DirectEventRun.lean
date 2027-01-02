import DirectEventPort

/-! Static row execution agrees with the original compact cursor-gate
lists. A halted state is retained by every unused layer. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}

abbrev Flag (p : Profile) := Option (Derive p) × Option (Final p)

def pair (z : Labels p) : Flag p := (z.derive,z.final)
def labels (t : Flag p) : Labels p := ⟨t.1,t.2⟩

def cutCode (p : Profile) (w : ℕ) : Cut p w ≃ Option (Fin (w+1) ⊕ Option (Flag p)) where
  toFun
    | .reject => none
    | .result i => some (.inl i)
    | .transform => some (.inr none)
    | .request z => some (.inr (some (pair z)))
  invFun
    | none => .reject
    | some (.inl i) => .result i
    | some (.inr none) => .transform
    | some (.inr (some z)) => .request (labels z)
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|(_|_)) <;> rfl

instance cutFinite (p : Profile) (w : ℕ) : Fintype (Cut p w) :=
  Fintype.ofEquiv _ (cutCode p w).symm

theorem cut_card (p : Profile) (w : ℕ) : Fintype.card (Cut p w) =
    w+1+(Fintype.card (Flag p)+1)+1 := by
  rw [Fintype.card_congr (cutCode p w),Fintype.card_option,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_option]

abbrev Status (p : Profile) (w u c : ℕ) :=
  (Cursors p w u × Head p u c) ⊕ Cut p w

variable [NeZero u]

def commit (op : Opcode p) (r : Cursors p w u) (s : Head p u c) :
    Move p w u c → Status p w u c
  | .halt x => .inr x
  | .stay y => .inl (updateState op r y,s)
  | .lane => .inl (updateState op r (idle p),after s s.log)
  | .observe v => .inl (updateState op r (v,(idle p).2),{s with log := s.log.tail})
  | .record j ct ret =>
    .inl (updateState op r (false,challengeBits (ct,ret)),
      {s with
        count := fun a => if a = j.1 then j.2.val + 1 else s.count a
        blocked := fun a z => decide ((j.1,ct.1,ct.2) = (a,z.1,z.2)) || s.blocked a z})
  | .decap v => .inl (updateState op r (false,decapBits (some v)),after s s.log.tail.tail)

variable (V : View p u c)

def advance (op : Opcode p) : Status p w u c → Status p w u c
  | .inr y => .inr y
  | .inl (r,s) => commit op r s (action op (key V op r s))

def finish : Status p w u c → Cut p w
  | .inr y => y
  | .inl (r,s) => if s.index = none then .result r.target else .reject

def replay (V : View p u c) : List (Opcode p) → Status p w u c → Cut p w
  | [], z => finish z
  | op::ops, z => replay V ops (advance V op z)

theorem halted (xs : List (Opcode p)) (y : Cut p w) :
    replay V xs (.inr y) = y := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem replay_eq (xs : List (Opcode p)) (r : Cursors p w u) (s : Head p u c) :
    replay V xs (.inl (r,s)) = scan V (compile w u xs) (bits r) s := by
  induction xs generalizing r s with
  | nil => simp [replay,finish,scan,compile,recover_ok]
  | cons op xs ih =>
    rw [replay,advance,compile,List.map_cons,scan,lower,recover_ok,← key_exact]
    cases e : action op (key V op r s) with
    | halt => exact halted V xs _
    | _ => simp only [commit,applyMove,next_ok,ih,compile]

def initial (p : Profile) (w u c : ℕ) [NeZero u] (i : Option ℕ)
    (xs : List (Tag p)) : Status p w u c :=
  .inl (start p w u,⟨fun _ => 0,fun _ _ => false,i,xs⟩)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout

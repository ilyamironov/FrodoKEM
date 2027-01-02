import ControlCompile

/-! A clocked interpreter for the public side of the adaptive controller.
Each tick is a single routed operation, with a separate slot for the record.
Queries split the clock into preparation, pre-query and post-query passes.
The depth counts nodes on a path, including measurements and queries. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Control.Structural
open scoped Classical
open QuantumChallengeCell
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {I J M H Y : Type} [Fintype I] [Fintype Y] {msg : H → J → M} {n q k d : ℕ}

def Within : Tree I J M Y H msg → ℕ → Prop
  | .done _, _ => True
  | .gate _ t, r | .probe _ _ _ t, r => 0 < r ∧ Within t (r-1)
  | .split _ t, r => 0 < r ∧ ∀ y, Within (t y) (r-1)

theorem Within.mono {t : Tree I J M Y H msg} (h : Within t d) (le : d ≤ n) :
    Within t n := by
  induction t generalizing d n with
  | done => trivial
  | gate _ _ ih | probe _ _ _ _ ih =>
    exact ⟨lt_of_lt_of_le h.1 le, ih h.2 (Nat.sub_le_sub_right le _)⟩
  | split _ _ ih =>
    exact ⟨lt_of_lt_of_le h.1 le, fun y => ih y (h.2 y) (Nat.sub_le_sub_right le _)⟩

inductive Pass
  | off | boot | pre (j : ℕ) | post (j : ℕ)
  deriving DecidableEq

def advance : Pass → Pass
  | .post 0 => .boot
  | .pre (i+1) => .pre i
  | .post (i+1) => .post i
  | _ => .off

/-- A routed instruction retains the operands of the source node. A fork
consults an already allocated record, without writing it. -/
inductive Inst (I Y : Type) [Fintype I] : ℕ → Type
  | nop {n : ℕ} : Inst I Y n
  | work {n : ℕ} (u : Unitary I) : Inst I Y n
  | save {n : ℕ} (f : I → Y) : Inst I Y (n+1)
  | fork {n : ℕ} (arms : Y → Inst I Y n) : Inst I Y (n+1)

def Inst.eval (z : Y) : {n : ℕ} → Inst I Y n → Unitary (Space I Y n)
  | _, .nop => LinearIsometryEquiv.refl ℂ _
  | n, .work u => liftGate Y u n
  | _+1, .save f => record z f _
  | n+1, .fork a => act (B := Space I Y n) fun y => (a y).eval z

def tick : Tree I J M Y H msg → (n : ℕ) → Pass → ℕ → Inst I Y n
  | .done _, _, _, _ => .nop
  | .gate u _, _, b, 0 => if b = .boot then .work u else .nop
  | .gate _ t, n, b, i+1 => tick t n b i
  | .probe p _ _ _, _, b, 0 => match b with
    | .pre 0 => .work p.prepare
    | .post 0 => .work p.reference
    | _ => .nop
  | .probe _ _ _ t, n, b, i+1 => tick t n (advance b) i
  | .split _ _, 0, _, _ => .nop
  | .split f _, _+1, b, 0 => if b = .boot then .save f else .nop
  | .split _ t, n+1, b, i+1 => .fork (fun y => tick (t y) n b i)

def chain (f : ℕ → Unitary I) : ℕ → Unitary I
  | 0 => LinearIsometryEquiv.refl ℂ _
  | r+1 => (f 0).trans (chain (fun i => f (i+1)) r)

private theorem act_id :
    act (fun _ : Y => LinearIsometryEquiv.refl ℂ (State I)) =
      LinearIsometryEquiv.refl ℂ _ := by apply LinearIsometryEquiv.ext; intro v; ext ⟨y,i⟩; rfl

private theorem chain_act (f : Y → ℕ → Unitary I) (r : ℕ) :
    chain (fun i => act (fun y => f y i)) r = act (fun y => chain (f y) r) := by
  induction r generalizing f with
  | zero => exact act_id.symm
  | succ r ih =>
    rw [chain, ih (fun y i => f y (i+1))]
    apply LinearIsometryEquiv.ext; intro v; ext ⟨y,i⟩
    rfl

def play (z : Y) (t : Tree I J M Y H msg) (n : ℕ) (b : Pass) (r : ℕ) :=
  chain (fun i => (tick t n b i).eval z) r

variable (z : Y) (t : Tree I J M Y H msg)

theorem play_gate (u : Unitary I) (b : Pass) :
    play z (.gate u t) n b (d+1) =
    (if b = .boot then liftGate Y u n else LinearIsometryEquiv.refl ℂ _).trans
      (play z t n b d) := by
  unfold play
  rw [chain]
  by_cases e : b = .boot <;> simp only [tick, e, ite_true, ite_false, Inst.eval]

theorem play_split (f : I → Y) (a : Y → Tree I J M Y H msg) (b : Pass) :
    play z (.split f a) (n+1) b (d+1) =
    (if b = .boot then record z f n else LinearIsometryEquiv.refl ℂ _).trans
      (act fun y => play z (a y) n b d) := by
  unfold play
  rw [chain]
  by_cases e : b = .boot <;> simp only [tick, e, ite_true, ite_false, Inst.eval]
  all_goals exact congrArg (fun U => LinearIsometryEquiv.trans _ U) (chain_act _ _)


def head (p : Probe I J M) (n : ℕ) : Pass → Unitary (Space I Y n)
  | .pre 0 => liftGate Y p.prepare n
  | .post 0 => liftGate Y p.reference n
  | _ => LinearIsometryEquiv.refl ℂ _

theorem play_probe (p : Probe I J M) (U : H → Unitary I) (s) (b : Pass) :
    play z (.probe p U s t) n b (d+1) =
      (head p n b).trans (play z t n (advance b) d) := by
  unfold play
  rw [chain]
  cases b with
  | pre i | post i => cases i <;> simp only [tick, head, Inst.eval]
  | _ => simp only [tick, head, Inst.eval]

theorem play_done (e : Finset I) (b : Pass) :
    play z (.done (msg := msg) e) n b d = LinearIsometryEquiv.refl ℂ _ := by
  unfold play
  simp only [tick, Inst.eval]
  induction d with
  | zero => rfl
  | succ d ih => rw [chain, ih]; rfl

theorem play_off (wd : Within t d) (n : ℕ) :
    play z t n .off d = LinearIsometryEquiv.refl ℂ _ := by
  induction t generalizing n d with
  | done => exact play_done ..
  | gate u t ih =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ wd.1).elim
    | succ d => rw [play_gate, ih (d:=d) wd.2]; rfl
  | probe p u s t ih =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ wd.1).elim
    | succ d => rw [play_probe, show advance .off = .off from rfl, ih (d:=d) wd.2]; rfl
  | split f a ih =>
    cases d with
    | zero => exact (Nat.lt_irrefl _ wd.1).elim
    | succ d =>
      cases n with
      | zero =>
        unfold play
        simp only [tick, Inst.eval]
        exact play_done (msg:=msg) z (∅ : Finset I) .off (n:=0) (d:=d+1)
      | succ n =>
        rw [play_split, show (fun y => play z (a y) n .off d) =
          (fun _ : Y => LinearIsometryEquiv.refl ℂ (State (Space I Y n))) from
            funext (fun y => ih y (wd.2 y) n), act_id]
        rfl
end
end Frodo.Security.QuantumPuncture.Rewind.Control.Structural

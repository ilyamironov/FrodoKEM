import UniformHistory

/-! # Cursor transitions without enumerating replies or ciphertexts

Each cursor takes a separate one-hot register. The latch and reply use
one bit per position. The inputs to the two controlled copies for a
destination are chosen statically by the opcode. On a skip, the first
copy keeps the old value and resets the skip bit. Otherwise the second
copy installs the update. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Compact

inductive Bit (p : Profile) (w u : ℕ)
  | target (i : Fin (w+1))
  | left (i : Fin (w+1))
  | right (i : Fin (w+1))
  | user (i : Fin u)
  | reply (i : Fin (replyWidth p))
  | skip
  | latch (i : Position p)
  deriving Fintype

abbrev Line (p : Profile) (w u : ℕ) := Bit p w u → Bool

def bits (r : Cursors p w u) : Line p w u
  | .target i => decide (i = r.target)
  | .left i => decide (i = r.left)
  | .right i => decide (i = r.right)
  | .user i => decide (i = r.user)
  | .reply i => r.reply i
  | .skip => r.skip
  | .latch i => r.latch i

inductive Pin (p : Profile) (w u : ℕ)
  | live (b : Bit p w u)
  | answer (i : Fin (replyWidth p))
  | measured
  | zero
  deriving Fintype

abbrev Socket (p : Profile) (w u : ℕ) := Pin p w u × Bool

def drivePin (x : Line p w u) (y : Reply p) : Pin p w u → Bool
  | .live i => x i
  | .answer i => y.2 i
  | .measured => y.1
  | .zero => false

def inputs (x : Line p w u) (y : Reply p) (i : Socket p w u) :=
  drivePin x y i.1 ^^ i.2

variable [NeZero u]

def hold : Bit p w u → Socket p w u
  | .skip => (.zero,false)
  | b => (.live b,false)

def source : Opcode p → Bit p w u → Socket p w u
  | .home, .target i | .home, .left i | .home, .right i => (.zero,decide (i = 0))
  | .home, .user i => (.zero,decide (i = 0))
  | .target, .target i => (.live (.target (i-1)),false)
  | .left, .left i => (.live (.left (i-1)),false)
  | .right, .right i => (.live (.right (i-1)),false)
  | .user, .user i => (.live (.user (i-1)),false)
  | .challenge, .reply i | .submit, .reply i | .decap _, .reply i => (.answer i,false)
  | .observe, .skip => (.measured,true)
  | .clear, .latch _ => (.zero,false)
  | .flipBit j, .latch i => (.live (.latch i),decide (i = j))
  | _, b => (.live b,false)

def mux (op : Opcode p) (x : Line p w u) (y : Reply p) (b : Bit p w u) :=
  inputs x y (if x .skip then hold b else source op b)

theorem mux_ok (op : Opcode p) (r : Cursors p w u) (y : Reply p) :
    mux op (bits r) y = bits (updateState op r y) := by
  funext b
  by_cases sk : r.skip
  · cases b <;> simp [mux,bits,sk,hold,inputs,drivePin,updateState]
  cases op <;> cases b <;>
    simp [mux,bits,sk,inputs,drivePin,source,updateState,sub_eq_iff_eq_add]
  rename_i j i
  by_cases h : i = j <;> simp [h,Function.update]

def wires (p : Profile) (w u : ℕ) :=
  3*(w+1) + u + replyWidth p + 1 + latchWidth p

def position (p : Profile) : Position p ≃ Fin (latchWidth p) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def splitBits (p : Profile) (w u : ℕ) : Bit p w u ≃
    (Fin (w+1) ⊕ Fin (w+1) ⊕ Fin (w+1) ⊕ Fin u ⊕ Fin (replyWidth p) ⊕ Fin 1 ⊕ Position p) where
  toFun
    | .target i => .inl i
    | .left i => .inr (.inl i)
    | .right i => .inr (.inr (.inl i))
    | .user i => .inr (.inr (.inr (.inl i)))
    | .reply i => .inr (.inr (.inr (.inr (.inl i))))
    | .skip => .inr (.inr (.inr (.inr (.inr (.inl 0)))))
    | .latch i => .inr (.inr (.inr (.inr (.inr (.inr i)))))
  invFun := Sum.elim .target (Sum.elim .left (Sum.elim .right
    (Sum.elim .user (Sum.elim .reply (Sum.elim (fun _ => .skip) .latch)))))
  left_inv b := by cases b <;> rfl
  right_inv b := by
    rcases b with _|_|_|_|_|i|_
    all_goals try rfl
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl

def prepend {n : ℕ} (k : ℕ) {I : Type} (e : I ≃ Fin n) : (Fin k ⊕ I) ≃ Fin (k+n) :=
  (Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv

def index (p : Profile) (w u : ℕ) : Bit p w u ≃ Fin (wires p w u) :=
  ((splitBits p w u).trans
    (prepend _ (prepend _ (prepend _ (prepend _ (prepend _ (prepend _ (position p)))))))).trans
    (finCongr (by unfold wires; omega))

def order (p : Profile) (w u : ℕ) :=
  (List.finRange (wires p w u)).map (index p w u).symm

theorem distinct : (order p w u).Nodup :=
  (List.nodup_finRange _).map (index p w u).symm.injective

theorem all (b : Bit p w u) : b ∈ order p w u :=
  List.mem_map.mpr ⟨_,List.mem_finRange _,(index p w u).symm_apply_apply b⟩

end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive

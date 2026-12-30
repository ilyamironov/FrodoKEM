import UniformHistory
import QAssembler

/-! # Physical Toffolis for a cursor transition

A fixed wire layout separates the live state, reply and next state. It
may include arbitrary spectator wires. The block leaves the two control
banks, the spectators and both oracle ports untouched. The target bank
need not start at zero.
-/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Expansion QuantumPuncture PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace StepCircuit
variable {p : Profile} {n : ℕ} {S A E : Type}

/-- E names all other work wires. The layout is a wire permutation,
independent of basis values. -/
abbrev Layout (S A E : Type) (n : ℕ) := (Wire S A ⊕ E) ≃ Fin n

variable (e : Layout S A E n)

def encode (h : Header p) (x : S → Bool) (y : A → Bool) (z : S → Bool) (u : E → Bool) :
    Register p n :=
  (h,fun j => Sum.elim (Sum.elim x (Sum.elim y z)) u (e.symm j))

def toffoli (g : Gate S A) : Local (Header p) n :=
  .ccx (e (.inl (.inl g.state))) (e (.inl (.inr (.inl g.answer))))
    (e (.inl (.inr (.inr g.target))))

def physical (p : Profile) (gs : List (Gate S A)) : List (Op p n) :=
  gs.map fun g => .localGate (toffoli e g)

theorem physical_length (p : Profile) (gs : List (Gate S A)) :
    (physical e p gs).length = gs.length := List.length_map _

/-- block includes a final identity. Its price has no oracle-dependent
part, no matter which prices are assigned to private and shared calls. -/
theorem physical_cost (p : Profile) (gs : List (Gate S A)) (q v s f : ℕ) :
    blockPhysical q (physical e p gs) = gs.length + 1 ∧
    (block (physical e p gs)).weighted v s f = (gs.length + 1)*f := by
  induction gs with
  | nil =>
    change 1 = 1 ∧ f = (0+1)*f
    simp
  | cons g gs ih =>
    have h : blockPhysical q (physical e p (g::gs)) =
        1 + blockPhysical q (physical e p gs) := by
      change (1 + ((physical e p gs).map (Op.physical q)).sum) + 1 =
        1 + (((physical e p gs).map (Op.physical q)).sum + 1)
      rw [Nat.add_assoc]
    rw [h, ih.1, List.length_cons]
    refine ⟨by omega,?_⟩
    change f + (block (physical e p gs)).weighted v s f = _
    rw [ih.2, Nat.succ_mul (gs.length+1), Nat.add_comm]

private theorem toggle_basis {H : Type} [Fintype H] [DecidableEq H]
    (i j k : Fin n) (ok : i ≠ k ∧ j ≠ k ∧ i ≠ j) (x : Core H n) (a : ℂ) :
    (Local.ccx i j k).run (EuclideanSpace.single x a) =
      EuclideanSpace.single (Local.toggle k (fun v => v.2 i && v.2 j) x) a := by
  simp only [Local.run,dite_eq_left ok,Local.toggleGate,EuclideanSpace.piLpCongrLeft_single]
  rfl

theorem toffoli_basis (g : Gate S A) (h : Header p) (x : S → Bool)
    (y : A → Bool) (z : S → Bool) (u : E → Bool) (a : ℂ) :
    (toffoli e g).run (EuclideanSpace.single (encode e h x y z u) a) =
      EuclideanSpace.single (encode e h x y (g.apply x y z) u) a := by
  unfold toffoli
  rw [toggle_basis _ _ _ (by simp [e.injective.eq_iff])]
  congr 1
  simp only [Local.toggle,encode,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  by_cases on : (x g.state && y g.answer) = true
  · rw [ite_eq_left on]
    refine Prod.ext rfl ?_
    funext j
    obtain ⟨v,rfl⟩ := e.surjective j
    rcases v with ((s | (r | t)) | w)
    · simp [Local.flip,e.injective.eq_iff]
    · simp [Local.flip,e.injective.eq_iff]
    · by_cases he : t = g.target <;>
        simp [Local.flip,e.injective.eq_iff,Gate.apply,one,on,he]
    · simp [Local.flip,e.injective.eq_iff]
  · have off : (x g.state && y g.answer) = false := Bool.eq_false_iff.mpr on
    have same : g.apply x y z = z := by funext i; simp [Gate.apply,off]
    rw [ite_eq_right on,same]

/-- Successive writes into the next bank commute as XOR masks. This
accounts for the difference between eval's right fold and execution order. -/
private theorem eval_cons (x : S → Bool) (y : A → Bool) (z : S → Bool)
    (g : Gate S A) (gs : List (Gate S A)) :
    eval x y (g.apply x y z) gs = eval x y z (g::gs) := by
  funext i
  rw [eval_affine x y (g.apply x y z),eval,Gate.apply,Gate.apply,eval_affine x y z]
  rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm _ (eval x y (fun _ => false) gs i)]

variable (t : Tape p) (T : Table p)

theorem physical_basis (gs : List (Gate S A)) (h : Header p)
    (x : S → Bool) (y : A → Bool) (z : S → Bool) (u : E → Bool) (a : ℂ) :
    Assembly.gate t T (block (physical e p gs))
      (EuclideanSpace.single (encode e h x y z u) a) =
      EuclideanSpace.single (encode e h x y (eval x y z gs) u) a := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    change Assembly.gate t T (block (physical e p gs))
      ((toffoli e g).run (EuclideanSpace.single (encode e h x y z u) a)) = _
    rw [toffoli_basis,ih,eval_cons]

theorem unpack (v : Register p n) :
    ∃ h x y z u, v = encode e h x y z u := by
  refine ⟨v.1, fun s => v.2 (e (.inl (.inl s))), fun a => v.2 (e (.inl (.inr (.inl a)))),
    fun s => v.2 (e (.inl (.inr (.inr s)))),fun i => v.2 (e (.inr i)),?_⟩
  refine Prod.ext rfl ?_
  funext i
  obtain ⟨v,rfl⟩ := e.surjective i
  rcases v with ((s | (r | j)) | w) <;> simp [encode]


/-- Uncomputation holds on all superpositions. Neither one-hot controls
nor a zero-initialized output are required for this identity. -/
theorem physical_twice (gs : List (Gate S A)) (v : State (Register p n)) :
    let U := Assembly.gate t T (block (physical e p gs))
    U (U v) = v := by
  intro U
  have hl (l : Register p n) (a : ℂ) :
      U (U (EuclideanSpace.single l a)) = EuclideanSpace.single l a := by
    obtain ⟨h,x,y,z,u,rfl⟩ := unpack e l
    unfold U
    rw [physical_basis, physical_basis]
    apply congrArg (fun r => EuclideanSpace.single (encode e h x y r u) a)
    funext i
    rw [eval_affine x y (eval x y z gs),eval_affine x y z]
    simp
  have h : v = ∑ l, EuclideanSpace.single l (v l) := by
    ext i
    simp [Pi.single_apply]
  calc
    _ = U (U (∑ l, EuclideanSpace.single l (v l))) := congrArg (fun a => U (U a)) h
    _ = _ := by simp only [map_sum,hl]; exact h.symm

end StepCircuit
end
end Frodo.Security.SeedOnly.UniformGate

import SecurityProofs.Quantum.ChallengeCell

/-! The fixed local alphabet. Work indices denote individual wires. The
two gates touching a port header have a separate bit implementation. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture QuantumChallengeCell
open scoped Classical
noncomputable section

abbrev Core (H : Type) (w : ℕ) := H × (Fin w → Bool)

inductive Local (H : Type) (w : ℕ)
  | x (i : Fin w)
  | cx (c i : Fin w)
  | ccx (a b i : Fin w)
  | had (i : Fin w)
  | t (i : Fin w)
  | tdg (i : Fin w)
  | read (v : H) (i : Fin w)
  | swap (u v : H) (c : Fin w)

variable {H : Type} {w : ℕ}

namespace Local

def flip (i : Fin w) (x : Fin w → Bool) := Function.update x i (!x i)

@[simp] theorem flip_twice (i : Fin w) (x : Fin w → Bool) :
    flip i (flip i x) = x := by simp [flip]

def toggle (i : Fin w) (pred : Core H w → Bool) (x : Core H w) : Core H w :=
  if pred x then (x.1, flip i x.2) else x

def toggleGate [Fintype H] (i : Fin w) (pred : Core H w → Bool)
    (h : ∀ y z, pred (y,flip i z) = pred (y,z)) : Unitary (Core H w) :=
  let f := toggle i pred
  have inv : Function.Involutive f := by
    rintro ⟨y,z⟩
    by_cases e : pred (y,z) = true <;> simp [f,toggle,e,h]
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f inv inv)

def swapHeader (u v : H) (c : Fin w) (x : Core H w) : Core H w :=
  if x.2 c then (Equiv.swap u v x.1,x.2) else x

def swapGate [Fintype H] (u v : H) (c : Fin w) : Unitary (Core H w) :=
  let f := swapHeader u v c
  have inv : Function.Involutive f := by
    rintro ⟨y,z⟩
    by_cases e : z c = true <;> simp [f,swapHeader,e]
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f inv inv)

/-- Isolate the addressed wire in the tensor layout. -/
def separate (i : Fin w) : Core H w ≃ (H × ({j : Fin w // j ≠ i} → Bool)) × Bool where
  toFun x := ((x.1, fun j => x.2 j.val), x.2 i)
  invFun x := (x.1.1, fun j => if h : j = i then x.2 else x.1.2 ⟨j,h⟩)
  left_inv := by
    rintro ⟨y,z⟩; simp; funext j; by_cases h : j = i <;> simp [h]
  right_inv := by
    rintro ⟨⟨y,z⟩,b⟩; simp; funext j; simp [j.property]

def onWire [Fintype H] (i : Fin w) (U : Unitary Bool) : Unitary (Core H w) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (separate (H:=H) i)
  (e.trans (act (fun _ => U))).trans e.symm


def hadMap (v : State Bool) : State Bool :=
  WithLp.toLp 2 fun b =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b then v false - v true else v false + v true)

private theorem hadNorm (v : State Bool) : ‖hadMap v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Bool => ℂ),PiLp.norm_sq_eq_of_L2 (fun _ : Bool => ℂ),
    Fintype.sum_bool,Fintype.sum_bool]
  simp only [hadMap,WithLp.ofLp_toLp,ite_true,Bool.false_eq_true,ite_false,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [parallelogram_law_with_norm ℂ (v false) (v true)]

def hadOne : Unitary Bool :=
  let f : State Bool →ₗᵢ[ℂ] State Bool :=
    { toFun := hadMap
      map_add' := by intro x y; ext i; cases i <;> simp [hadMap] <;> ring
      map_smul' := by intro c v; ext i; cases i <;> simp [hadMap] <;> ring
      norm_map' := hadNorm }
  f.toLinearIsometryEquiv rfl

def phaseOne : Unitary Bool :=
  let ζ := Complex.exp (((Real.pi/4:ℝ) : ℂ) * Complex.I)
  let f : ℂ →ₗᵢ[ℂ] ℂ :=
    { toFun := fun z => ζ * z
      map_add' := mul_add ζ
      map_smul' := by intro c v; simp; ring
      norm_map' := by intro z; change ‖ζ*z‖ = ‖z‖; simp only [norm_mul,ζ,Complex.norm_exp_ofReal_mul_I,one_mul] }
  LinearIsometryEquiv.piLpCongrRight 2 fun b =>
    if b then f.toLinearIsometryEquiv rfl else LinearIsometryEquiv.refl ℂ _

/-- Repeated indices in a gate requiring distinct wires denote the identity. -/
def run [Fintype H] : Local H w → Unitary (Core H w)
  | .x i => toggleGate i (fun _ => true) (by simp)
  | .cx c i =>
    if e : c ≠ i then toggleGate i (fun x => x.2 c) (by simp [flip,e])
    else LinearIsometryEquiv.refl ℂ _
  | .ccx a b i =>
    if e : a ≠ i ∧ b ≠ i ∧ a ≠ b then
      toggleGate i (fun x => x.2 a && x.2 b) (by simp [flip,e.1,e.2.1])
    else LinearIsometryEquiv.refl ℂ _
  | .had i => onWire i hadOne
  | .t i => onWire i phaseOne
  | .tdg i => onWire i phaseOne.symm
  | .read v i => toggleGate i (fun x => decide (x.1 = v)) (by simp)
  | .swap u v c => swapGate u v c

end Local
end
end Frodo.Security.SeedOnly.UniformGate

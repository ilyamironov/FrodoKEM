import AddressLimitLocal

/-! On states initially supported by a given address set the entire
output only depends on the entries at reachable addresses. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressLimit
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins RewindAmplify Assembly
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

def Agree (s : Finset (Pair p)) (h h' : Tape p) (T T' : Table p) :=
  ∀ a ∈ s, h a.2 = h' a.2 ∧ Shared.read T a.1 = Shared.read T' a.1

variable {s : Finset (Pair p)} {ψ : State (Register p w)}
  {h h' : Tape p} {T T' : Table p}

theorem Supports.solo (hs : Supports s ψ) (g : Op p w) (eq : Agree s h h' T T') :
    Assembly.gate h T g.lower ψ = Assembly.gate h' T' g.lower ψ := by
  cases g with
  | shared =>
    ext ⟨⟨⟨a,b⟩,r⟩,u⟩
    change ((expand p w).run T) ψ (((a,b),r),u) =
           ((expand p w).run T') ψ (((a,b),r),u)
    rw [expand_apply,expand_apply]
    by_cases hm : (a,r.1) ∈ s
    · have q : Shared.read T a = Shared.read T' a := (eq _ hm).2
      rw [q]
    · trans 0
      · apply hs
        exact hm
      · symm
        apply hs
        exact hm
  | privateHash =>
    ext ⟨⟨r,a,y⟩,u⟩
    rw [AddressSupport.hash,AddressSupport.hash]
    by_cases hm : (r.1,a) ∈ s
    · have q : h a = h' a := (eq _ hm).1
      rw [q]
    · trans 0
      · apply hs
        exact hm
      · symm
        apply hs
        exact hm
  | _ => rfl

theorem Supports.agree (hs : Supports s ψ) (gs : List (Op p w))
    (eq : Agree (reach s gs) h h' T T') :
    Assembly.gate h T (UniformGate.block gs) ψ =
    Assembly.gate h' T' (UniformGate.block gs) ψ := by
  induction gs generalizing s ψ with
  | nil => rfl
  | cons g gs ih =>
    change Assembly.gate h T (UniformGate.block gs) (Assembly.gate h T g.lower ψ) =
      Assembly.gate h' T' (UniformGate.block gs) (Assembly.gate h' T' g.lower ψ)
    have he : Agree s h h' T T' := fun i hi => eq i (reach_subset _ (g::gs) hi)
    rw [hs.solo g he]
    exact ih (hs.op h' T' g) eq

variable {I : Type} [Fintype I]

theorem along_agree (e : I → Register p w) (inj : Function.Injective e)
    (clean : ∀ i, addr (e i).1 = blank p) (gs : List (Op p w))
    (U : Tape p → Table p → Unitary I)
    (ok : ∀ h T, Along e (U h T) (Assembly.gate h T (UniformGate.block gs)))
    (eq : Agree (touched gs) h h' T T') : U h T = U h' T' := by
  apply LinearIsometryEquiv.ext
  intro φ
  let v : I → ℂ := fun i => φ i
  let ψ : State (Register p w) := WithLp.toLp 2 (Function.extend e v (fun _ => 0))
  have lift : ∀ i, ψ (e i) = φ i := fun i => inj.extend_apply v (fun _ => 0) i
  have supp : Supports {blank p} ψ := by
    intro x hx
    have ne : ¬ ∃ i, e i = x := by
      rintro ⟨i,rfl⟩
      exact hx (Finset.mem_singleton.mpr (clean i))
    change Function.extend e v (fun _ => 0) x = 0
    simp [Function.extend,ne]
  ext i
  rw [← ok h T φ ψ lift i,← ok h' T' φ ψ lift i,supp.agree gs eq]


end
end Frodo.Security.SeedOnly.UniformGate.AddressLimit

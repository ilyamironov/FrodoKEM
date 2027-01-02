import DirectEventBank
import MatHeaderAlong
import SynthReaderParse
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout Hardware QuantumChallengeCell
open Physical.HeaderGate (Along)
namespace Ports

variable {I O J C D : Type} {N : ℕ} (src : I ↪ Fin N) (dst : O ↪ Fin N)
    (pins : J → I → Bool)

theorem double_add {H : Type} (r : Core H N) (v : I → Bool) :
    Hardware.add src (Hardware.add src r v) v = r := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : ∃ j, src j = i
  · obtain ⟨j,rfl⟩ := h
    simp [Hardware.add,here]
  · simp only [Hardware.add,other _ _ _ _ (not_exists.mp h)]

theorem twice {H : Type} (r : Core H N) (v : O → Bool) :
    store dst (store dst r v) (r.2 ∘ dst) = r := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : ∃ j, dst j = i
  · obtain ⟨j,rfl⟩ := h
    rw [here]; rfl
  · simp only [other _ _ _ _ (not_exists.mp h)]

local notation "X" => C × D × (O → Bool) × J
local notation "R" => Register p N
local notation "Y" => C × D × (O → Bool) × J × R

/-- Copy history signals and exchange the payload with the selector's
destination. The layout is reversible even for dirty workspace. -/
def route : R × X ≃ Y where
  toFun
    | (r,c,d,v,y) =>
      let z := Hardware.add src r (pins y)
      (c,d,z.2 ∘ dst,y,store dst z v)
  invFun
    | (c,d,v,y,z) => (Hardware.add src (store dst z v) (pins y),c,d,z.2 ∘ dst,y)
  left_inv := by
    rintro ⟨r,c,d,v,y⟩
    simp only [twice,double_add]
    exact congrArg (fun f => (r,c,d,f,y)) (funext (here dst _ v))
  right_inv := by
    rintro ⟨c,d,v,y,z⟩
    simp only [double_add,twice]
    exact congrArg (fun f => (c,d,f,y,z)) (funext (here dst z v))

variable [Fintype O] [Fintype C] [Fintype D] [Fintype J]

def wrap {L K : Type} [Fintype L] [Fintype K] (e : L ≃ K) (V : Unitary K) : Unitary L :=
  let A := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  (A.trans V).trans A.symm

theorem relocate {L K A : Type} [Fintype L] [Fintype K] [Fintype A]
    (i : A → L) (e : L ≃ K) (U : Unitary A) (V : Unitary K)
    (a : Along (fun x => e (i x)) U V) : Along i U (wrap e V) := by
  intro s t agree x
  simp only [wrap,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft',Equiv.symm_symm]
  exact a s (WithLp.toLp 2 fun k => t (e.symm k))
    (fun j => by simpa using agree j) x

theorem blocked {L K : Type} [Fintype L] [Fintype K]
    {i : L → K} {U : Unitary L} {V : Unitary K} (a : Along i U V) (C : Type) [Fintype C] :
    Along (fun x : C × L => (x.1,i x.2)) (act fun _ => U) (act fun _ => V) := by
  intro s t agree
  rintro ⟨c,x⟩
  exact a (WithLp.toLp 2 fun z => s (c,z)) (WithLp.toLp 2 fun z => t (c,z))
    (fun j => agree (c,j)) x

def surround (g : Unitary R) : Unitary (R × X) :=
  wrap (route src dst pins) (act fun _ => act fun _ => act fun _ => act fun _ => g)

def embed (x : (O → Bool) × J) : J × R :=
  (x.2,store dst (store src (initial p N) (pins x.2)) x.1)

theorem link (apart : ∀ j i, src i ≠ dst j)
    (g : Unitary R) (U : Unitary ((O → Bool) × J))
    (good : Along (embed src dst pins) U (act fun _ => g)) :
    Along (fun x : X => (initial p N,x)) (act fun _ => act fun _ => U)
      (surround src dst pins g) := by
  apply relocate
  have he (x : X) : route src dst pins (initial p N,x) =
      (x.1,x.2.1,(fun _ : O => false),embed src dst pins x.2.2) := by
    have atSrc : Hardware.add src (initial p N) (pins x.2.2.2) =
        store src (initial p N) (pins x.2.2.2) := by
      unfold Hardware.add
      congr 1
      funext i
      exact Bool.false_xor _
    have out := read_away src dst (fun i j => (apart j i).symm) (initial p N) (pins x.2.2.2)
    change (_,_,(Hardware.add src _ _).2 ∘ dst,_,store dst (Hardware.add src _ _) _) = _
    rw [atSrc,out]
    rfl
  simp_rw [he]
  have payload : Along (fun x => ((fun _ : O => false),embed src dst pins x))
      U (act fun _ => act fun _ => g) := by
    intro s t agree x
    exact good _ (WithLp.toLp 2 fun y => t ((fun _ => false),y)) agree x
  exact blocked (blocked payload D) C

end Ports
end
end Frodo.Security.SeedOnly.UniformGate.SynthReader

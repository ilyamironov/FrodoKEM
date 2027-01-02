import MatFetchPort
import StructControlWire
import UniformPrivate

/-! A black-box obstruction in the existing target alphabet. Renaming
private addresses absent from every header literal commutes with an
arbitrary gate list, provided the private function respects that renaming.
No classicality or restriction on the work bits is needed. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressSupport
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open Rewind PrivateCoins Assembly RewindAmplify MatrixOracle
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 880000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

abbrev Key (p : Profile) := Figure5QuantumCPA.Addr p

def literals : Local (Header p) w → List (Key p)
  | .read x _ => [x.2.1]
  | .swap x y _ => [x.2.1,y.2.1]
  | _ => []

def names : Op p w → List (Key p)
  | .localGate g => literals g
  | _ => []

def support (xs : List (Op p w)) := xs.flatMap names

theorem length_le (xs : List (Op p w)) : (support xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp [support]
  | cons x xs ih =>
    have b : (names x).length ≤ 2 := by
      cases x with
      | localGate g => cases g <;> simp [names,literals]
      | _ => simp [names]
    rw [support,List.flatMap_cons,List.length_append,←support,List.length_cons]
    omega

variable (σ : Equiv.Perm (Key p))

def port : Equiv.Perm (Header p) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))

def rename (w : ℕ) : Equiv.Perm (Register p w) :=
  Equiv.prodCongr (port σ) (Equiv.refl _)

def respects (s t : State (Register p w)) := ∀ x, s x = t (rename σ w x)

variable {σ} {s t : State (Register p w)}

theorem port_fixed (r : Header p) (f : σ r.2.1 = r.2.1) : port σ r = r := by
  change (r.1,σ r.2.1,r.2.2) = r
  rw [f]

theorem respects.toggle (st : respects σ s t) (i : Fin w)
    (f : Register p w → Bool) (hf : ∀ a b, f (a, Local.flip i b) = f (a,b))
    (inv : ∀ x, f (rename σ w x) = f x) :
    respects σ (Local.toggleGate i f hf s) (Local.toggleGate i f hf t) := by
  intro x
  change s (Local.toggle i f x) = t (Local.toggle i f (rename σ w x))
  rw [st]
  unfold Local.toggle
  rw [inv]
  cases f x <;> rfl

theorem respects.onWire (st : respects σ s t) (i : Fin w) (U : Unitary Bool) :
    respects σ (Local.onWire i U s) (Local.onWire i U t) := by
  intro x
  have e : Structural.Control.slice i x s =
      Structural.Control.slice i (rename σ w x) t := by
    ext b
    exact st (x.1,Function.update x.2 i b)
  rw [← Structural.Control.at_wire i x,← Structural.Control.at_wire i (rename σ w x),
    Structural.Control.sliced,Structural.Control.sliced,e]
  rfl

theorem respects.localGate (st : respects σ s t) (g : Local (Header p) w)
    (fix : ∀ a ∈ literals g, σ a = a) : respects σ (g.run s) (g.run t) := by
  cases g with
  | x i => exact st.toggle i (fun _ => true) (fun _ _ => rfl) (fun _ => rfl)
  | cx a i =>
    rw [Local.run]
    split
    · exact st.toggle i _ _ (fun _ => rfl)
    · exact st
  | ccx a b i =>
    rw [Local.run]
    split
    · exact st.toggle i _ _ (fun _ => rfl)
    · exact st
  | had i => exact st.onWire i _
  | t i => exact st.onWire i _
  | tdg i => exact st.onWire i _
  | read r i =>
    rw [Local.run]
    apply st.toggle
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change port σ x.1 = r ↔ x.1 = r
    have e := port_fixed r (fix _ (by simp [literals]))
    have a : port σ x.1 = r ↔ x.1 = r :=
      ⟨fun h => (port σ).injective (h.trans e.symm),fun h => h ▸ e⟩
    exact a
  | swap u v i =>
    have hu := port_fixed u (fix _ (by simp [literals]))
    have hv := port_fixed v (fix _ (by simp [literals]))
    intro x
    change s (Local.swapHeader u v i x) = t (Local.swapHeader u v i (rename σ w x))
    rw [st]
    have aux [DecidableEq (Header p)] :
        port σ (Equiv.swap u v x.1) = Equiv.swap u v (port σ x.1) := by
      by_cases a : x.1 = u
      · rw [a,hu,Equiv.swap_apply_left,hv]
      by_cases b : x.1 = v
      · rw [b,hv,Equiv.swap_apply_right,hu]
      have ua : port σ x.1 ≠ u := (port σ).injective.ne a ∘ (fun e => e.trans hu.symm)
      have vb : port σ x.1 ≠ v := (port σ).injective.ne b ∘ (fun e => e.trans hv.symm)
      rw [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne ua vb]
    have e : (rename σ w x).2 i = x.2 i := rfl
    unfold Local.swapHeader
    rw [e]
    cases x.2 i
    · rfl
    · let : DecidableEq (Header p) := Classical.typeDecidableEq _
      exact congrArg (fun j => t (j,x.2)) aux

theorem respects.drive (st : respects σ s t) (src : Option (ReplyPin p)) (dst : ReplyPin p)
    (i : Fin w) : respects σ (ReplyPin.atPort src dst i s) (ReplyPin.atPort src dst i t) := by
  intro x
  have e : ReplyPin.fire src dst (port σ x.1) (x.2 i) =
      ReplyPin.fire src dst x.1 (x.2 i) := by
    rcases src with _|(_|_) <;> rfl
  change s (ReplyPin.drive src dst x.1 (x.2 i),x.2) =
    t (ReplyPin.drive src dst (port σ x.1) (x.2 i),x.2)
  rw [st]
  unfold ReplyPin.drive
  rw [e]
  cases ReplyPin.fire src dst x.1 (x.2 i) <;> cases dst <;> rfl

open GHS25.Selector QROM GHSFrodo
variable (h : Tape p) (T : Table p)

theorem hash (s : State (Register p w)) (r : PortT p) (a : Key p)
    (y : Bits (p.secBytes*8)) (u : Bits w) :
    Assembly.gate h T (Op.privateHash (p:=p) (w:=w)).lower s ((r,a,y),u) =
      s ((r,a,wordXor y (privateCode p (h a))),u) := by
  let e := UniformGate.viewH p w
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : D (xorGate e (privateCode p) h s) =
      Reprogram.controlled (fun _ _ v => privateCode p v) h (D s) := by
    simp only [D,xorGate, Multiplex.relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun v : State (Basis _ _ _) => v (a,y,r,u)) eq

theorem respects.op (st : respects σ s t) (g : Op p w)
    (fix : ∀ a ∈ names g, σ a = a) (inv : ∀ a, h (σ a) = h a) :
    respects σ (Assembly.gate h T g.lower s) (Assembly.gate h T g.lower t) := by
  cases g with
  | localGate g => exact st.localGate g fix
  | tap j i =>
    exact st.toggle i (fun x => ReplyPin.get x.1 j) (fun _ _ => rfl)
      (by intro x; cases j <;> rfl)
  | drive a b i => exact st.drive a b i
  | shared =>
    rintro ⟨⟨⟨a,b⟩,r⟩,u⟩
    change ((expand p w).run T) s (((a,b),r),u) =
      ((expand p w).run T) t (((a,b),(σ r.1,r.2)),u)
    rw [expand_apply,expand_apply]
    exact st _
  | privateHash =>
    rintro ⟨⟨r,a,y⟩,u⟩
    change Assembly.gate h T (Op.privateHash (p:=p) (w:=w)).lower s ((r,a,y),u) =
      Assembly.gate h T (Op.privateHash (p:=p) (w:=w)).lower t ((r,σ a,y),u)
    rw [hash,hash,inv]
    exact st _

theorem respects.block (st : respects σ s t) (gs : List (Op p w))
    (fix : ∀ a ∈ support gs, σ a = a) (inv : ∀ a, h (σ a) = h a) :
    respects σ (Assembly.gate h T (UniformGate.block gs) s)
      (Assembly.gate h T (UniformGate.block gs) t) := by
  induction gs generalizing s t with
  | nil => exact st
  | cons g gs ih =>
    rw [support,List.flatMap_cons,←support] at fix
    exact ih (st.op h T g (fun a m => fix a (List.mem_append_left _ m)) inv)
      (fun a m => fix a (List.mem_append_right _ m))

theorem prepared_rename (gs : List (Op p w)) (fix : ∀ a ∈ support gs, σ a = a)
    (inv : ∀ a, h (σ a) = h a) (x y : Register p w) :
    prepared (Assembly.gate h T (block gs)) x y =
      prepared (Assembly.gate h T (block gs)) (rename σ w x) (rename σ w y) := by
  have start : respects σ (Loader.vector x) (Loader.vector (rename σ w x)) := by
    intro v
    simp [Loader.vector]
  exact start.block h T gs fix inv y

/-- A correct test using any pure input and arbitrary garbage cannot
distinguish two unmentioned names in the same orbit. -/
theorem sameFlag (gs : List (Op p w)) (fix : ∀ a ∈ support gs, σ a = a)
    (inv : ∀ a, h (σ a) = h a) (x : Register p w) (i : Fin w) {P Q : Prop}
    (hx : ∀ y, prepared (Assembly.gate h T (block gs)) x y ≠ 0 → (y.2 i = true ↔ P))
    (hy : ∀ y, prepared (Assembly.gate h T (block gs)) (rename σ w x) y ≠ 0 →
      (y.2 i = true ↔ Q)) : P ↔ Q := by
  let U := Assembly.gate h T (block gs)
  have nz : ∃ z, prepared U x z ≠ 0 := by
    by_contra! hz
    have zero : U (Loader.vector x) = U 0 := by
      rw [map_zero]
      ext j
      exact hz j
    have e := congrArg (fun v : State (Register p w) => v x) (U.injective zero)
    simp [Loader.vector] at e
  obtain ⟨z,ok⟩ := nz
  have other := prepared_rename h T gs fix inv x z
  exact (hx z ok).symm.trans (hy (rename σ w z) (fun e => ok (other.trans e)))

/-- If every pair can be separated (the oracle may differ between
experiments), at most one address in the family can be absent. -/
theorem separating {I : Type} [Fintype I] (gs : List (Op p w)) (key : I ↪ Key p)
    (sep : ∀ i j, key i ∉ support gs → key j ∉ support gs → i = j) :
    Fintype.card I ≤ (support gs).length + 1 := by
  let kept := Finset.univ.filter (fun i => key i ∈ support gs)
  have inc : kept.image key ⊆ (support gs).toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have lo := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ key.injective] at lo
  have absent : keptᶜ.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact sep i j (by simpa [kept] using hi) (by simpa [kept] using hj)
  have tot := Finset.card_add_card_compl kept
  have le := lo.trans (List.toFinset_card_le _)
  omega

end
end Frodo.Security.SeedOnly.UniformGate.AddressSupport

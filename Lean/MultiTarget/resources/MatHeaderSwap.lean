import MatHeaderFan

/-! Controlled exchange of a frame split across the compact header and
a spill. All scratch bits return to zero, including the membership flag. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000
set_option maxHeartbeats 360000
variable {H : Type} {a n k w : ℕ}

structure Pins (a n : ℕ) where
  f : Fin a → Fin n
  g : Fin a → Fin n
  e : Fin n
  t : Fin n
  c : Fin n
  r : Fin n
  apart : Apart f g e t
  inj : Function.Injective f
  ctrl : outside f c
  drive : outside f r
  cr : c ≠ r
  ct : c ≠ t
  tr : t ≠ r

namespace Pins
variable (P : Pins a n)

def isClean (x : Word n) := x P.e = false ∧ (∀ j, x (P.g j) = false)

def mark (u v : H × Word a) :=
  matchFrame P.f P.g P.e P.t u ++ matchFrame P.f P.g P.e P.t v

def exchange (u v : H × Word a) : List (Atom H n) :=
  P.mark u v ++ [.ccx P.c P.t P.r] ++ [.swap u.1 v.1 P.r] ++
    fan H P.f P.r u.2 v.2 ++ [.ccx P.c P.t P.r] ++ P.mark u v

theorem size (u v : H × Word a) :
    (P.exchange u v).length ≤ 17*a+15 := by
  simp only [exchange,mark,List.length_append,List.length_singleton]
  have := match_size P.f P.g P.e P.t u
  have := match_size P.f P.g P.e P.t v
  have := fan_size H P.f P.r u.2 v.2
  omega

variable [DecidableEq H]

theorem match_both (h : H) (x : Word n) (u v : H × Word a)
    (clean : P.isClean x) :
    Runs (P.mark u v) (h,x) (h,put x P.t (flags (h,x ∘ P.f) u v)) := by
  have first := match_run h x _ _ _ _ u P.apart clean.1 clean.2
  let z := put x P.t (decide ((h,x ∘ P.f) = u))
  have step := match_run h z _ _ _ _ v P.apart
    ((other _ _ P.apart.et).trans clean.1) (fun j =>
      (other _ _ (P.apart.tg j).symm).trans (clean.2 j))
  have same : z ∘ P.f = x ∘ P.f := funext (fun i => other _ _ (P.apart.tf i).symm)
  rw [same] at step
  unfold z at step
  rw [put_put] at step
  exact first.join step

theorem exchange_run (h k : H) (x y : Word n) (u v : H × Word a)
    (clean : P.isClean x) (ht : x P.t = false) (hr : x P.r = false)
    (predicted : (k,y ∘ P.f) = trans (h,x ∘ P.f) u v (x P.c))
    (rest : ∀ i, outside P.f i → y i = x i) :
    Runs (P.exchange u v) (h,x) (k,y) := by
  let s := (h,x ∘ P.f)
  let b := flags s u v
  let enabled := x P.c && b
  let z := put x P.t b
  let z' := put z P.r enabled
  let q := put y P.t b
  let q' := put q P.r enabled
  have major := split_trans s u v (x P.c)
  dsimp only at major
  rw [←predicted] at major
  have on : z' P.r = enabled := by simp [z',z,other _ _ P.tr.symm,hr]
  have left : Runs (P.mark u v) (h,x) (h,z) := P.match_both h x u v clean
  have load : Runs [.ccx P.c P.t P.r] (h,z) (h,z') := by
    have f := ccx h z P.cr P.tr P.ct
    have eq : z P.c = x P.c := other _ _ P.ct
    have bit : z P.t = b := by simp [z,ht]
    rw [eq,bit] at f
    exact f
  have sw : Runs [.swap u.1 v.1 P.r] (h,z') (k,z') := by
    have st := swap h u.1 v.1 z' P.r
    rw [on] at st
    have eq : k = trans h u.1 v.1 enabled := major.1
    rw [eq]
    exact st
  have fs : Runs (fan H P.f P.r u.2 v.2) (k,z') (k,q') := by
    apply fan_run _ _ _ _ _ _ _ P.inj P.drive
    · intro j
      rw [on]
      dsimp only [q',z',q,z]
      simp only [other _ _ (P.drive j).symm,other _ _ (P.apart.tf j).symm]
      exact major.2 j
    · intro i hi
      by_cases er : i = P.r
      · subst i; simp only [q',z',put_here,q,z,other _ _ P.tr.symm,rest _ hi]
      by_cases et : i = P.t
      · subst i; simp only [q',z',other _ _ er,q,z,put_here,rest _ hi]
      simp only [q',z',other _ _ er,q,z,other _ _ et,rest _ hi]
  have unload : Runs [.ccx P.c P.t P.r] (k,q') (k,q) := by
    have f := ccx k q' P.cr P.tr P.ct
    have ec : q' P.c = x P.c := by
      simp only [q',q,other _ _ P.cr,other _ _ P.ct,rest _ P.ctrl]
    have et : q' P.t = b := by
      simp [q',q,other _ _ P.tr,rest _ P.apart.tf,ht]
    rw [ec,et] at f
    unfold q' enabled at f
    simp only [put_put,Bool.xor_self,put_off] at f
    exact f
  have right : Runs (P.mark u v) (k,q) (k,y) := by
    have qc : P.isClean q := by
      refine ⟨?_,fun j => ?_⟩
      · exact (other _ _ P.apart.et).trans ((rest _ P.apart.ef).trans clean.1)
      · exact (other _ _ (P.apart.tg j).symm).trans
          ((rest _ (fun i => (P.apart.fg i j).symm)).trans (clean.2 j))
    have flagEq : flags (k,q ∘ P.f) u v = b := by
      have same : q ∘ P.f = y ∘ P.f := funext fun i => other _ _ (P.apart.tf i).symm
      rw [same,predicted,flags_after]
    have f := P.match_both k q u v qc
    rw [flagEq] at f
    unfold q at f
    simp only [put_put,Bool.xor_self,put_off] at f
    exact f
  exact ((((left.join load).join sw).join fs).join unload).join right

end Pins
end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate

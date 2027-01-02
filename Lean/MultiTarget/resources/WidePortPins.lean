import WidePortShadow

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Simulation PrivateCoins Assembly Physical.Suffix MatrixOracle
variable {p : Profile} {w k u c q : ℕ}
open Physical.HeaderGate (Along)
open private Source.Translate.replace from UniformTranslate
variable {a b : ℕ}

private theorem flipL (x : Bits a) (y : Bits b) (i : Fin a) :
    Local.flip (Fin.castAdd b i) (concat (x,y)) = concat (Local.flip i x,y) := by
  rw [Local.flip,low,Physical.Suffix.replace]; rfl

private theorem flipR (x : Bits a) (y : Bits b) (i : Fin b) :
    Local.flip (Fin.natAdd a i) (concat (x,y)) = concat (x,Local.flip i y) := by
  rw [Local.flip,high,Source.Translate.replace]; rfl

abbrev base (p : Profile) := keyBits p + rowBits p + (bits p + p.secBytes*8)

def work (p : Profile) (k : ℕ) (i : Fin w) : Fin (size p w k) :=
  Fin.castAdd k (Fin.natAdd (base p) i)

def wire (w k : ℕ) : ReplyPin p → Fin (size p w k)
  | .inl i => Fin.castAdd k (Fin.castAdd w (Fin.castAdd (bits p+p.secBytes*8) (Fin.natAdd (keyBits p) i)))
  | .inr i => Fin.castAdd k (Fin.castAdd w (Fin.natAdd (keyBits p+rowBits p) (Fin.natAdd (bits p) i)))

theorem apart (j : ReplyPin p) (i : Fin w) : wire w k j ≠ work p k i := by
  intro eq
  cases j <;> simp [wire,work,base] at eq <;> exact ne _ _ eq

theorem inject (p : Profile) (w k : ℕ) : Function.Injective (wire (p:=p) w k) := by
  rintro (i|i) (j|j) eq <;> simp [wire] at eq ⊢
  · exact eq
  · exact (ne _ _ eq).elim
  · exact (ne _ _ eq.symm).elim
  · exact eq

variable (r : Register p k) (x : Register p w)

theorem get_wire (j : ReplyPin p) :
    (encode r x).2 (wire w k j) = ReplyPin.get x.1 j := by
  cases j <;> simp [encode,wire,low,high,ReplyPin.get]

theorem get_work (i : Fin w) : (encode r x).2 (work p k i) = x.2 i := by
  simp [encode,work,base,low,high]

theorem toggle_wire (j : ReplyPin p) :
    ((encode r x).1,Local.flip (wire w k j) (encode r x).2) =
      encode r (ReplyPin.toggle j x.1,x.2) := by
  cases j <;> simp [encode,wire,flipL,flipR,ReplyPin.toggle]

theorem toggle_work (i : Fin w) :
    ((encode r x).1,Local.flip (work p k i) (encode r x).2) =
      encode r (x.1,Local.flip i x.2) := by
  simp [encode,work,base,flipL,flipR]

def tap (w k : ℕ) (j : ReplyPin p) (i : Fin w) : Local (Header p) (size p w k) :=
  .cx (wire w k j) (work p k i)

def drive (w k : ℕ) (src : Option (ReplyPin p)) (dst : ReplyPin p) (i : Fin w) :
    Local (Header p) (size p w k) :=
  match src with
  | none => .cx (work p k i) (wire w k dst)
  | some j => .ccx (work p k i) (wire w k j) (wire w k dst)

theorem tap_along (j : ReplyPin p) (i : Fin w) :
    Along (encode r) (ReplyPin.atWork j i) (tap w k j i).run := by
  rw [tap,Local.run,dite_eq_left (apart (k:=k) j i)]
  intro s t eq x
  change t (Local.toggle _ (fun y => y.2 (wire w k j)) (encode r x)) =
    s (Local.toggle i (fun y => ReplyPin.get y.1 j) x)
  simp only [Local.toggle,get_wire]
  split
  · rw [toggle_work,eq]
  · exact eq _

theorem drive_along (src : Option (ReplyPin p)) (dst : ReplyPin p) (i : Fin w) :
    Along (encode r) (ReplyPin.atPort src dst i) (drive w k src dst i).run := by
  cases src with
  | none =>
    rw [drive,Local.run,dite_eq_left (apart dst i).symm]
    intro s t eq x
    change t (Local.toggle _ (fun y => y.2 (work p k i)) (encode r x)) =
      s (ReplyPin.drive none dst x.1 (x.2 i),x.2)
    simp only [Local.toggle,get_work,ReplyPin.drive,ReplyPin.fire,Bool.and_true]
    split
    · rw [toggle_wire,eq]
    · exact eq _
  | some j =>
    by_cases h : j = dst
    · subst j
      rw [drive,Local.run,dite_eq_right (by simp)]
      intro s t eq x
      change t (encode r x) = s (ReplyPin.drive (some dst) dst x.1 (x.2 i),x.2)
      simp [ReplyPin.drive,ReplyPin.fire,eq]
    · have neq : work p k i ≠ wire w k dst ∧ wire w k j ≠ wire w k dst ∧
          work p k i ≠ wire w k j :=
        ⟨(apart dst i).symm,(inject p w k).ne h,(apart j i).symm⟩
      rw [drive,Local.run,dite_eq_left neq]
      intro s t eq x
      change t (Local.toggle _ (fun y => y.2 (work p k i) && y.2 (wire w k j)) (encode r x)) =
        s (ReplyPin.drive (some j) dst x.1 (x.2 i),x.2)
      simp only [Local.toggle,get_work,get_wire,ReplyPin.drive,ReplyPin.fire,decide_eq_true h,Bool.true_and]
      split
      · rw [toggle_wire,eq]
      · exact eq _

theorem tap_cost (j : ReplyPin p) (i : Fin w) : (tap w k j i).gates (portWidth p) = 1 := rfl

theorem drive_cost (src : Option (ReplyPin p)) (dst : ReplyPin p) (i : Fin w) :
    (drive w k src dst i).gates (portWidth p) = 1 := by cases src <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.WidePort

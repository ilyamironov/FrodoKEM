import MatHeaderBank

/-! Bring two basis labels together on a single wire. The first added
wire marks membership and the second identifies the second label. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {I H : Type} {n : ℕ}

def pair (a b : Bool) : Word 2 := fun i => if i = 0 then a else b

theorem put_zero (a b c : Bool) : put (pair a b) 0 c = pair (a ^^ c) b := by
  funext i
  by_cases h : i = 0
  · subst i; rw [put_here]; rfl
  · rw [other _ _ h]; simp [pair,h]

theorem put_one (a b c : Bool) : put (pair a b) 1 c = pair a (b ^^ c) := by
  funext i
  by_cases h : i = 1
  · subst i; rw [put_here]; rfl
  · have h0 : i = 0 := by omega
    subst i; rw [other _ _ h]; rfl

abbrev width (n : ℕ) := n+2+(n+3)

def form (z : Reg H n) (a b : Bool) : Reg H (width n) :=
  pack (fun _ : Fin (n+3) => false) z (pair a b)

def embed (z : Reg H n) := form z false false

variable [DecidableEq H]

def arrange (x y : Reg H n) (z : Reg H n) :=
  if z = x ∨ z = y then form x true (decide (z ≠ x)) else embed z

def prep (x y : Reg H n) : List (Atom H (width n)) :=
  let j := Function.Embedding.refl (Fin (n+3))
  get j x (0 : Fin 2) ++
    if x = y then [] else get j y (0 : Fin 2) ++ get j y (1 : Fin 2) ++ move j x y (1 : Fin 2)

theorem prep_size (x y : Reg H n) : (prep x y).length ≤ 29*n+24 := by
  let j := Function.Embedding.refl (Fin (n+3))
  have a := get_bound j x (0 : Fin 2)
  have b := get_bound j y (0 : Fin 2)
  have c := get_bound j y (1 : Fin 2)
  have d := move_bound j x y (1 : Fin 2)
  unfold j at a b c d
  unfold prep
  dsimp only
  split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem prep_run (x y z : Reg H n) :
    Runs (prep x y) (embed z) (arrange x y z) := by
  let j := Function.Embedding.refl (Fin (n+3))
  let r : Word (n+3) := fun _ => false
  have clean' : clean j r := fun _ => rfl
  have first := get_run j r clean' z x (pair false false) 0
  rw [put_zero,Bool.false_xor] at first
  unfold prep
  dsimp only
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,List.append_nil]
    refine Eq.trans first ?_
    by_cases q : z = x
    · subst z; simp [arrange,form,r]
    · simp [arrange,q,form,embed,r]
  rw [ite_eq_right h]
  have second := get_run j r clean' z y (pair (decide (z=x)) false) 0
  rw [put_zero] at second
  have third := get_run j r clean' z y (pair (decide (z=x) ^^ decide (z=y)) false) 1
  rw [put_one,Bool.false_xor] at third
  have last := move_run j r clean' z x y (pair (decide (z=x) ^^ decide (z=y)) (decide (z=y))) 1
  have ok := first.join (((second.join third).join last))
  refine Eq.trans ok ?_
  by_cases e : z = x
  · subst z; simp [arrange,h,form,pair,Physical.HeaderGate.trans,r]
  by_cases f : z = y
  · subst z; simp [arrange,e,form,pair,Physical.HeaderGate.trans,r]
  · simp [arrange,e,f,form,pair,Physical.HeaderGate.trans,embed,r]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse

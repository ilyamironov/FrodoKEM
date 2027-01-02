import StructControlBits
import MatHeaderAlong

/-! Each local gate receives one extra control. Every control path
has a fixed circuit and one reusable temporary bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open QuantumPuncture Physical HeaderGate
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
variable {H : Type} {n : ℕ}

def mark (a : Fin n) : Local H (n+2) := .ccx (en n) (atBit a) (tmp n)

def compile : Local H n → List (Local H (n+2))
  | .x i => [.cx (en n) (atBit i)]
  | .cx a i => [.ccx (en n) (atBit a) (atBit i)]
  | .ccx a b i =>
    if a ≠ i ∧ b ≠ i ∧ a ≠ b then
      [mark a,.ccx (tmp n) (atBit b) (atBit i),mark a]
    else []
  | .had i => controlledH (en n) (atBit i)
  | .t i => [mark i,.t (tmp n),mark i]
  | .tdg i => [mark i,.tdg (tmp n),mark i]
  | .read u i => [.read u (tmp n),.ccx (en n) (tmp n) (atBit i),.read u (tmp n)]
  | .swap u v i => [mark i,.swap u v (tmp n),mark i]

theorem length_le (g : Local H n) : (compile g).length ≤ 15 := by
  cases g <;> simp only [compile,controlledH,turn,undo,List.length_append,List.length_reverse,List.length_map,List.length_cons,List.length_nil] <;> try decide
  split <;> simp

variable [Fintype H] (e : Bool)

def choose (g : Local H n) : Unitary (Core H n) :=
  if e then g.run else LinearIsometryEquiv.refl ℂ _

private theorem mark_run (i : Fin n) (t : Bool) (x : Core H n) (v : State (Core H (n+2))) :
    (mark i).run v (tag e t x) = v (tag e (t ^^ (e && x.2 i)) x) := by
  rw [mark,ccx _ _ _ (by simp),enable,source]
  cases e <;> cases eq : x.2 i <;> simp

private theorem mark_read (u : H) (t : Bool) (x : Core H n) (v : State (Core H (n+2))) :
    (Local.read u (tmp n)).run v (tag e t x) =
      v (tag e (t ^^ decide (x.1 = u)) x) := by
  rw [read,show (tag e t x).1 = x.1 from rfl]
  by_cases eq : x.1 = u <;> simp [eq]

private theorem tri (a b i : Fin n) (ne : a ≠ i ∧ b ≠ i ∧ a ≠ b) :
    Along (tag e false) (choose e (.ccx a b i : Local H n))
      (chain (compile (.ccx a b i))) := by
  intro s t eq x
  rw [compile,ite_eq_left ne]
  change (mark a).run ((Local.ccx (tmp n) (atBit b) (atBit i)).run
    ((mark a).run t)) (tag e false x) = _
  rw [mark_run,ccx _ _ _ (by simp [ne.2.1]),scratch,source]
  cases e <;> cases h : x.2 a <;> cases k : x.2 b <;>
    simp only [Bool.false_xor,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,ite_false,
      invert_source,mark_run,choose] <;>
    simp [invert,Local.flip,Function.update_of_ne ne.1,h,k,eq,ccx _ _ _ ne]

private theorem controlled_read (u : H) (i : Fin n) :
    Along (tag e false) (choose e (.read u i)) (chain (compile (.read u i))) := by
  intro s t eq x
  change (Local.read u (tmp n)).run ((Local.ccx (en n) (tmp n) (atBit i)).run
    ((Local.read u (tmp n)).run t)) (tag e false x) = _
  rw [mark_read,ccx _ _ _ (by simp),enable,scratch]
  have fst : (invert i x).1 = x.1 := rfl
  cases e <;> by_cases h : x.1 = u <;> simp [h,mark_read,choose,read u i s x,eq,fst]

private theorem controlled_swap (u v : H) (i : Fin n) :
    Along (tag e false) (choose e (.swap u v i)) (chain (compile (.swap u v i))) := by
  intro s t eq x
  change (mark i).run ((Local.swap u v (tmp n)).run ((mark i).run t)) (tag e false x) = _
  rw [mark_run]
  let y := (Equiv.swap u v x.1,x.2)
  have sw (q : Bool) : Local.swapHeader u v (tmp n) (tag e q x) =
      if q then tag e q y else tag e q x := by rw [Local.swapHeader,scratch];rfl
  change (mark i).run t (Local.swapHeader u v (tmp n) (tag e _ x)) = _
  rw [sw]
  have act : (Local.swap u v i).run s x = s (if x.2 i then y else x) := rfl
  cases e <;> cases h : x.2 i <;> simp [choose,mark_run,act,y,h,eq]

theorem local_ok (g : Local H n) :
    Along (tag e false) (choose e g) (chain (compile g)) := by
  cases g with
  | x i =>
    intro s t eq x
    change (Local.cx (en n) (atBit i)).run t (tag e false x) = _
    rw [cx _ _ (by simp),enable]
    have act : (Local.x i).run s x = s (invert i x) := rfl
    cases e <;> simp [choose,act,eq]
  | cx a i =>
    intro s t eq x
    change (Local.ccx (en n) (atBit a) (atBit i)).run t (tag e false x) = _
    by_cases h : a ≠ i
    · rw [ccx _ _ _ (by simp [h]),enable,source]
      cases e <;> cases h' : x.2 a <;> simp [choose,cx _ _ h,h',eq]
    · simp [not_ne_iff.mp h,choose,Local.run,eq]
  | ccx a b i =>
    by_cases h : a ≠ i ∧ b ≠ i ∧ a ≠ b
    · exact tri e a b i h
    · intro s t eq x
      simp [compile,h,chain,choose,Local.run,eq]
  | had i =>
    intro s t eq x
    rw [compile,controlledH_apply _ _ (by simp),enable]
    cases e
    · exact eq _
    · exact Suffix.on_gate (pair true false) (.had i) s t eq x
  | t i =>
    intro s t eq x
    change (mark i).run ((Local.t (tmp n)).run ((mark i).run t)) (tag e false x) = _
    rw [mark_run,phase,scratch,mark_run]
    cases e <;> cases h : x.2 i <;> simp [choose,phase,h,eq]
  | tdg i =>
    intro s t eq x
    change (mark i).run ((Local.tdg (tmp n)).run ((mark i).run t)) (tag e false x) = _
    rw [mark_run,phaseInv,scratch,mark_run]
    cases e <;> cases h : x.2 i <;> simp [choose,phaseInv,h,eq]
  | read u i => exact controlled_read e u i
  | swap u v i => exact controlled_swap e u v i

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control

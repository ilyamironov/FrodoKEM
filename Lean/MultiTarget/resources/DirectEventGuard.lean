import DirectEventBits

/-! Each table row has a guard of constant formula size. The selected
counter, refusal cell and data port are static addresses inside a row. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open NormalForm.BitCircuit
variable {k d : ℕ}

def countGuard (j : Option (Fin c)) : Command p w u → Formula p w u c k
  | .challenge i => .var (.number i j)
  | _ => .bit (decide (none = j))

def denyGuard (d : Bool) : Command p w u → Formula p w u c k
  | .submit i ct => eqBit (.var (.refusal i ct)) d
  | _ => .bit (decide (false = d))

def guard (op : Opcode p) (z : Key p w u c) : Formula p w u c k :=
  let (r,zero,(t,t'),j,d,a) := z
  let g := dispatch r op
  both (.var (.cursor r)) (both (eqBit (.var (.before 0)) zero)
    (both (.var (.tag 0 t)) (both (.var (.tag ⟨1,by omega⟩ t'))
      (both (countGuard j g) (both (denyGuard d g)
        (.var (.port (.inl (address j d t g,a)))))))))

variable (bits : PortBit p w u c → Bool) (r : Cursors p w u) (s : Head p u c)

theorem countGuard_eval (j : Option (Fin c)) (g : Command p w u) :
    (countGuard (k:=k) j g).eval (value bits (.inl (r,s))) =
      decide (number s g = j) := by cases g <;> rfl

theorem denyGuard_eval (d : Bool) (g : Command p w u) :
    (denyGuard (c:=c) (k:=k) d g).eval (value bits (.inl (r,s))) =
      decide (refused s g = d) := by cases g <;> rfl

def Staged (V : View p u c) (bits : PortBit p w u c → Bool) :=
  ∀ a d, bits (.inl (a,d)) = decide (load V a = d)

theorem guard_eval (V : View p u c) (ok : Staged V bits)
    (op : Opcode p) (z : Key p w u c) :
    (guard (k:=k) op z).eval (value bits (.inl (r,s))) = true ↔ key V op r s = z := by
  unfold Staged at ok
  obtain ⟨v,f,⟨t,t'⟩,j,e,a⟩ := z
  have hd : s.log[0]? = s.log.head? := by cases s.log <;> rfl
  have tl : s.log[1]? = s.log.tail.head? := by cases s.log with
    | nil => rfl
    | cons _ l => cases l <;> rfl
  simp only [guard,both,eqBit,Expr.eval,countGuard_eval,denyGuard_eval,
    value,liveBit,ok,Fin.val_zero,first_threshold,hd,tl,Bool.and_eq_true,decide_eq_true_eq,
    key,front,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem guard_off (op : Opcode p) (z : Key p w u c) (y : Cut p w) :
    (guard (k:=k) op z).eval (value bits (.inr y)) = false := by
  obtain ⟨_,_,⟨_,_⟩,_,_,_⟩ := z
  rfl

theorem guard_size (op : Opcode p) (z : Key p w u c) :
    (guard (k:=k) op z).size ≤ 8 := by
  obtain ⟨v,_,⟨_,_⟩,_,_,_⟩ := z
  simp only [guard,both,eqBit,Expr.size]
  cases dispatch v op <;> simp [countGuard,denyGuard,eqBit,Expr.size]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout

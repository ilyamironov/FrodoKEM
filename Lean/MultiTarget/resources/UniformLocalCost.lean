import UniformLocal
import Polynomial

/-! Bit implementations of the two port operations. All equality
ladders are uncomputed, including after changing the port address. -/
namespace Frodo.Security.SeedOnly.UniformGate
open QuantumPuncture Simulation
open scoped Classical
noncomputable section

def localRate (a : ℕ) := 25*a+4

theorem localRate_poly {a : ℕ → ℕ} (h : Poly a) : Poly (fun n => localRate (a n)) :=
  ((Poly.const 25).mul h).add (Poly.const 4)

namespace PortGate

abbrev Bits (a : ℕ) := Fin a → Bool
def blank (a : ℕ) : Bits a := fun _ => false

/-- One Toffoli controlled by the enable bit and a literal of the
input bit. Charge X gates around a negative control in the worst case. -/
def checkBit (x v en t : Bool) : Bool :=
  let y := if v then x else !x
  t ^^ (en && y)

/-- The temporary bit at the head of the bank accumulates a match
and controls the tail. The base gate is a CNOT. -/
def ladder : (a : ℕ) → Bits a → Bits a → Bool → Bool → Bits a → Bool × Bits a × ℕ
  | 0, _, _, en, t, tmp => (t ^^ en,tmp,1)
  | n+1, x, v, en, t, tmp =>
    let s := checkBit (x 0) (v 0) en (tmp 0)
    let (y,tail,k) := ladder n (x ∘ Fin.succ) (v ∘ Fin.succ) s t (tmp ∘ Fin.succ)
    (y,Fin.cons (checkBit (x 0) (v 0) en s) tail,3+k+3)

private theorem splitEq {n : ℕ} (x v : Bits (n+1)) :
    x = v ↔ x 0 = v 0 ∧ x ∘ Fin.succ = v ∘ Fin.succ := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨e,h⟩
    funext i
    exact Fin.cases e (fun j => congrFun h j) i

private theorem cons_blank (n : ℕ) : Fin.cons false (blank n) = blank (n+1) := by
  funext i
  exact Fin.cases rfl (fun j => by simp [blank]) i

theorem ladder_clean (a : ℕ) (x v : Bits a) (en t : Bool) :
    ladder a x v en t (blank a) = (t ^^ (en && decide (x=v)),blank a,6*a+1) := by
  induction a generalizing en t with
  | zero =>
    have h : x = v := Subsingleton.elim _ _
    simp [ladder,h]
  | succ n ih =>
    have check : checkBit (x 0) (v 0) en false = (en && decide (x 0 = v 0)) := by
      cases (x 0) <;> cases (v 0) <;> simp [checkBit]
    have clear : checkBit (x 0) (v 0) en (en && decide (x 0 = v 0)) = false := by
      cases (x 0) <;> cases (v 0) <;> simp [checkBit]
    rw [ladder, show blank (n+1) 0 = false by rfl,
      show blank (n+1) ∘ Fin.succ = blank n by rfl, check, ih]
    have eq : decide (x = v) = (decide (x 0 = v 0) && decide (x ∘ Fin.succ = v ∘ Fin.succ)) := by
      apply Bool.eq_iff_iff.mpr
      simp [splitEq x v]
    simp only [clear, cons_blank, Bool.and_assoc, eq]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- For each bit where u and v differ, XOR the membership flag into
that bit. The count also charges a slot for each skipped CNOT. -/
def fan : (a : ℕ) → Bits a → Bits a → Bits a → Bool → Bits a × ℕ
  | 0,x,_,_,_ => (x,0)
  | n+1,x,u,v,b =>
    let (tail,k) := fan n (x ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ) b
    (Fin.cons (if u 0 = v 0 then x 0 else x 0 ^^ b) tail,k+1)

theorem fan_action (a : ℕ) (x u v : Bits a) (b : Bool) :
    fan a x u v b = ((fun j => if u j = v j then x j else x j ^^ b),a) := by
  induction a with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    rw [fan,ih]
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp


variable {a : ℕ}

def member (x u v : Bits a) (en : Bool) :=
  (en && decide (x=u)) ^^ (en && decide (x=v))

def exchange (x u v : Bits a) (en : Bool) :=
  if en then Equiv.swap u v x else x

theorem move (x u v : Bits a) (en : Bool) :
    fan a x u v (member x u v en) = (exchange x u v en,a) := by
  rw [fan_action]
  cases en with
  | false => simp [member,exchange]
  | true =>
    by_cases same : u = v
    · subst v; simp [exchange]
    by_cases left : x = u
    · subst x
      simp only [member,same,exchange,Equiv.swap_apply_left]
      refine Prod.ext ?_ rfl
      funext j
      by_cases h : u j = v j
      · simp [h]
      · have : (!u j) = v j := by cases e : u j <;> cases f : v j <;> simp_all
        simp [this,h]
    by_cases right : x = v
    · subst x
      simp only [member,left,exchange,Equiv.swap_apply_right]
      refine Prod.ext ?_ rfl
      funext j
      by_cases h : u j = v j
      · simp [h]
      · have : (!v j) = u j := by cases e : u j <;> cases f : v j <;> simp_all
        simp [this,h]
    simp [member,left,right,exchange,Equiv.swap_apply_of_ne_of_ne left right]

theorem member_invariant (x u v : Bits a) (en : Bool) :
    member (exchange x u v en) u v en = member x u v en := by
  cases en with
  | false => rfl
  | true =>
    by_cases left : x = u
    · subst x
      by_cases e : u = v
      · subst v; simp [exchange]
      simp [exchange,member,e,Ne.symm e]
    by_cases right : x = v
    · subst x
      simp [exchange,member,left,Ne.symm left]
    simp [exchange,Equiv.swap_apply_of_ne_of_ne left right]

def transpose (x u v : Bits a) (en flag : Bool) (tmp : Bits a) : Bits a × Bool × Bits a × ℕ :=
  let (f₁,t₁,k₁) := ladder a x u en flag tmp
  let (f₂,t₂,k₂) := ladder a x v en f₁ t₁
  let (y,k₃) := fan a x u v f₂
  let (f₄,t₄,k₄) := ladder a y v en f₂ t₂
  let (f₅,t₅,k₅) := ladder a y u en f₄ t₄
  (y,f₅,t₅,k₁+k₂+k₃+k₄+k₅)

theorem transpose_clean (x u v : Bits a) (en : Bool) :
    transpose x u v en false (blank a) =
      (exchange x u v en,false,blank a,localRate a) := by
  unfold transpose
  simp only [ladder_clean,Bool.false_xor]
  rw [← member, move]
  dsimp only
  have undo : ((member x u v en ^^ (en && decide (exchange x u v en=v))) ^^
      (en && decide (exchange x u v en=u))) = false := by
    rw [← member_invariant x u v en]
    unfold member
    simp
  simp only [undo,Prod.mk.injEq,true_and,localRate]
  omega


variable {H : Type} {w : ℕ}

def encode (e : H ↪ Bits a) (x : Core H w) : Core (Bits a) w := (e x.1,x.2)

/-- A constant enable bit is prepared and erased by two X gates. -/
def read (v : Bits a) (i : Fin w) (x : Core (Bits a) w) (en : Bool) (tmp : Bits a) :
    Core (Bits a) w × Bool × Bits a × ℕ :=
  let (b,t,k) := ladder a x.1 v (!en) (x.2 i) tmp
  ((x.1,Function.update x.2 i b),!(!en),t,k+2)

def swap (u v : Bits a) (i : Fin w) (x : Core (Bits a) w) (flag : Bool) (tmp : Bits a) :
    Core (Bits a) w × Bool × Bits a × ℕ :=
  let (y,f,t,k) := transpose x.1 u v (x.2 i) flag tmp
  ((y,x.2),f,t,k)

theorem read_clean (e : H ↪ Bits a) (v : H) (i : Fin w) (x : Core H w) :
    read (e v) i (encode e x) false (blank a) =
      (encode e (Local.toggle i (fun y => decide (y.1=v)) x),false,blank a,6*a+3) := by
  rcases x with ⟨h,z⟩
  by_cases eq : h = v
  · subst h; simp [read,ladder_clean,encode,Local.toggle,Local.flip]
  · simp [read,ladder_clean,encode,Local.toggle,eq]

private theorem swap_image (e : H ↪ Bits a) (u v h : H) :
    Equiv.swap (e u) (e v) (e h) = e (Equiv.swap u v h) := by
  by_cases left : h = u
  · subst h; simp
  by_cases right : h = v
  · subst h; simp
  rw [Equiv.swap_apply_of_ne_of_ne left right]
  exact Equiv.swap_apply_of_ne_of_ne (fun e' => left (e.injective e')) (fun e' => right (e.injective e'))

theorem swap_clean (e : H ↪ Bits a) (u v : H) (i : Fin w) (x : Core H w) :
    swap (e u) (e v) i (encode e x) false (blank a) =
      (encode e (Local.swapHeader u v i x),false,blank a,localRate a) := by
  by_cases h : x.2 i = true <;>
    simp [swap,transpose_clean,encode,Local.swapHeader,exchange,h,swap_image]

/-- Amplitude equality on the encoding with the scratch wires blank.
The basis operation is an involution, hence the same formula implements
the adjoint. -/
theorem read_gate [Fintype H] (e : H ↪ Bits a) (v : H) (i : Fin w) (x : Core H w)
    (ψ : State (Core H w)) (ρ : Core (Bits a) w → Bool → Bits a → ℂ)
    (agree : ∀ y, ρ (encode e y) false (blank a) = ψ y) :
    let q := read (e v) i (encode e x) false (blank a)
    ρ q.1 q.2.1 q.2.2.1 = (Local.read v i).run ψ x ∧ q.2.2.2 ≤ localRate a := by
  rw [read_clean]
  exact ⟨agree _,by dsimp [localRate]; omega⟩

theorem swap_gate [Fintype H] (e : H ↪ Bits a) (u v : H) (i : Fin w) (x : Core H w)
    (ψ : State (Core H w)) (ρ : Core (Bits a) w → Bool → Bits a → ℂ)
    (agree : ∀ y, ρ (encode e y) false (blank a) = ψ y) :
    let q := swap (e u) (e v) i (encode e x) false (blank a)
    ρ q.1 q.2.1 q.2.2.1 = (Local.swap u v i).run ψ x ∧ q.2.2.2 = localRate a := by
  rw [swap_clean]
  exact ⟨agree _,rfl⟩

end PortGate

namespace Local

variable {H : Type} {w : ℕ}

def gates (a : ℕ) : Local H w → ℕ
  | .read _ _ => 6*a+3
  | .swap _ _ _ => localRate a
  | _ => 1

def scratch (a : ℕ) : Local H w → ℕ
  | .read _ _ | .swap _ _ _ => a+1
  | _ => 0

theorem price (a : ℕ) (g : Local H w) :
    g.gates a ≤ localRate a ∧ g.scratch a ≤ a+1 ∧ a+1 ≤ localRate a := by
  cases g <;> simp only [gates,scratch,localRate] <;> omega

end Local
end
end Frodo.Security.SeedOnly.UniformGate

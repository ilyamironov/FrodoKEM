import UniformLocalCost
import UniformPorts

/-! A fixed list of distinct literals implements reversible membership
by toggling one bit on each equality. The same equality ladder is reused
after every comparison. No lookup into the shared oracle occurs here. -/
namespace Frodo.Security.SeedOnly.UniformGate.RowCheck
open Frodo Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
variable {H : Type} {w : ℕ}

def wire (b : Bool) : Bits 1 := fun _ => b

private theorem toggle (h v : H) (b : Bool) :
    Local.toggle 0 (fun x : Core H 1 => decide (x.1 = v)) (h, wire b) =
      (h, wire (b ^^ decide (h=v))) := by
  by_cases e : h = v
  · subst v
    simp only [Local.toggle,decide_true,ite_true,Prod.mk.injEq,true_and]
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [Local.flip,wire]
  · simp [Local.toggle,e]

private theorem step {v : H} {vs : List H} (ok : (v :: vs).Nodup) (h : H) (b : Bool) :
    ((b ^^ decide (h ∈ vs)) ^^ decide (h=v)) = (b ^^ decide (h ∈ v :: vs)) := by
  by_cases e : h = v
  · subst v
    simp [(List.nodup_cons.mp ok).1]
  · simp [e]

/-- Count all equality gates, including both X gates for the enable wire.
The trailing identity is charged once even on the empty list. -/
def measure (vs : List (Bits w)) (x : Core (Bits w) 1) (en : Bool) (tmp : Bits w) :
    Core (Bits w) 1 × Bool × Bits w × ℕ :=
  vs.foldr (fun v r =>
    let (y,f,s,k) := PortGate.read v 0 r.1 r.2.1 r.2.2.1
    (y,f,s,r.2.2.2+k)) (x,en,tmp,1)

def fee (w n : ℕ) := 1+n*(6*w+3)

theorem measure_clean (code : H ↪ Bits w) (vs : List H) (ok : vs.Nodup) (h : H) (b : Bool) :
    measure (vs.map code) (code h,wire b) false (PortGate.blank w) =
      ((code h,wire (b ^^ decide (h ∈ vs))),false,PortGate.blank w,fee w vs.length) := by
  induction vs with
  | nil => simp [measure,fee]
  | cons v vs ih =>
    simp only [List.map_cons, measure, List.foldr_cons]
    unfold measure at ih
    rw [ih (List.nodup_cons.mp ok).2]
    have eq := PortGate.read_clean code v (0 : Fin 1) (h,wire (b ^^ decide (h ∈ vs)))
    rw [toggle] at eq
    unfold PortGate.encode at eq
    simp only [eq,step ok]
    simp [fee,Nat.succ_mul,Nat.add_assoc]

variable [Fintype H]

def matrix (p : Profile) : List H → Shared.Circuit p (Core H 1)
  | [] => .fixed (LinearIsometryEquiv.refl ℂ _)
  | v :: vs => .seq (.fixed (Local.read v 0).run) (matrix p vs)

theorem matrix_charge (p : Profile) (vs : List H) (q l : ℕ) :
    (matrix p vs).charge q l = (vs.length+1)*l := by
  induction vs with
  | nil => simp [matrix,Shared.Circuit.charge]
  | cons v vs ih =>
    rw [matrix,Shared.Circuit.charge,Shared.Circuit.charge,ih,List.length_cons,Nat.succ_mul (vs.length+1) l]
    omega

theorem matrix_apply {p : Profile} (T : Table p) (vs : List H) (ok : vs.Nodup)
    (ψ : State (Core H 1)) (h : H) (b : Bool) :
    ((matrix p vs).run T) ψ (h,wire b) = ψ (h,wire (b ^^ decide (h ∈ vs))) := by
  induction vs generalizing ψ with
  | nil =>
    change ψ _ = _
    simp
  | cons v vs ih =>
    rw [matrix,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,ih (List.nodup_cons.mp ok).2]
    change ψ (Local.toggle 0 (fun x : Core H 1 => decide (x.1=v))
      (h,wire (b ^^ decide (h ∈ vs)))) = _
    rw [toggle,step ok]

end
end Frodo.Security.SeedOnly.UniformGate.RowCheck

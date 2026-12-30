import QMatrixCore

/-! # Traversing output wires with one shared bank of scratch registers -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo.Algebraic
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
variable {d n r c : ℕ}
namespace Circuit
variable {X Y Z : Type}

/-- The two blocks have disjoint targets and share X. -/
def together (p : Circuit (X × Y)) (q : Circuit (X × Z)) : Circuit (X × Y × Z) :=
  let fst : (X × Y × Z) ≃ ((X × Y) × Z) := (Equiv.prodAssoc X Y Z).symm
  let snd : (X × Y × Z) ≃ ((X × Z) × Y) :=
    ⟨fun (x,y,z) => ((x,z),y), fun ((x,z),y) => (x,y,z), fun _ => rfl, fun _ => rfl⟩
  (relabel fst (p.left Z)).seq (relabel snd (q.left Y))

theorem together_apply (p : Circuit (X × Y)) (q : Circuit (X × Z)) (x : X) (y : Y) (z : Z) :
    (p.together q).perm (x,y,z) =
      let a := p.perm (x,y)
      let b := q.perm (a.1,z)
      (b.1,a.2,b.2) := rfl

private def splitHead (X Y : Type) (n : ℕ) :
    (X × (Fin (n+1) → Y)) ≃ (X × Y × (Fin n → Y)) where
  toFun v := (v.1, v.2 0, fun i => v.2 i.succ)
  invFun v := (v.1, Fin.cons v.2.1 v.2.2)
  left_inv v := by
    apply Prod.ext
    · rfl
    dsimp only
    funext i
    exact Fin.cases rfl (fun j => by simp) i
  right_inv v := by simp

def bank : (n : ℕ) → (Fin n → Circuit (X × Y)) → Circuit (X × (Fin n → Y))
  | 0, _ => skip _
  | n+1, f => relabel (splitHead X Y n) ((f 0).together (bank n (fun i => f i.succ)))

theorem bank_apply (f : Fin n → Circuit (X × Y)) (x : X) (y : Fin n → Y)
    (g : Fin n → Y) (h : ∀ i, (f i).perm (x,y i) = (x,g i)) :
    (bank n f).perm (x,y) = (x,g) := by
  induction n with
  | zero =>
    have : y = g := funext fun i => Fin.elim0 i
    rw [this]
    rfl
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => y i.succ) (fun i => g i.succ)
      (fun i => h i.succ)
    change (splitHead X Y n).symm
      (((f 0).together (bank n fun i => f i.succ)).perm (x,y 0,fun i => y i.succ)) = _
    rw [together_apply, h 0]
    dsimp only
    rw [ht]
    exact (splitHead X Y n).symm_apply_apply (x,g)

theorem bank_cost (f : Fin n → Circuit (X × Y)) (k a : ℕ)
    (h : ∀ i, (f i).gates = k ∧ (f i).aux ≤ a) :
    (bank n f).gates = n*k ∧ (bank n f).aux ≤ a := by
  induction n with
  | zero => simp [bank,skip]
  | succ n ih =>
    obtain ⟨hg,ha⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    change (f 0).gates + (bank n fun i => f i.succ).gates = (n+1)*k ∧
      max (f 0).aux (bank n fun i => f i.succ).aux ≤ a
    exact ⟨by rw [(h 0).1,hg,Nat.succ_mul,Nat.add_comm],max_le (h 0).2 ha⟩

end Circuit

def xorMat (u v : Mat d r c) : Mat d r c := fun i j => u i j ^^^ v i j
def xorBody (u v : Body d n) : Body d n := ⟨xorMat u.B' v.B',xorMat u.C v.C⟩

namespace Words

private def reveal (d : ℕ) : Circuit (Registers d × Residue d) :=
  let f : Registers d × Residue d → Registers d × Residue d := fun (s,y) => (s,y ^^^ s.1)
  ⟨Function.Involutive.toPerm f (by rintro ⟨s,y⟩; simp only [f,cancel]), d, 0⟩

/-- Conjugate a bank of d CNOTs by the accumulator computation. -/
def write (p : Circuit (Registers d)) :=
  (((p.left (Residue d)).seq (reveal d))).seq (p.rev.left (Residue d))

theorem write_apply (p : Circuit (Registers d)) (s : Registers d) (t : Residue d) :
    (write p).perm (s,t) = (s,t ^^^ (p.perm s).1) := by
  change (p.perm.symm (p.perm s),t ^^^ (p.perm s).1) = _
  rw [Equiv.symm_apply_apply]

def matrix (p : Fin r → Fin c → Circuit (Registers d)) :
    Circuit (Registers d × Mat d r c) :=
  Circuit.bank r fun i => Circuit.bank c fun j => write (p i j)

theorem matrix_apply (p : Fin r → Fin c → Circuit (Registers d)) (s : Registers d)
    (t : Mat d r c) :
    (matrix p).perm (s,t) = (s,xorMat t (fun i j => ((p i j).perm s).1)) :=
  Circuit.bank_apply _ _ _ _ fun _ =>
    Circuit.bank_apply _ _ _ _ fun _ => write_apply _ _ _

theorem matrix_cost (p : Fin r → Fin c → Circuit (Registers d)) (k a : ℕ)
    (h : ∀ i j, (p i j).gates = k ∧ (p i j).aux ≤ a) :
    (matrix p).gates = r*(c*(2*k+d)) ∧ (matrix p).aux ≤ a := by
  refine Circuit.bank_cost _ _ _ fun i => Circuit.bank_cost _ _ _ fun j => ?_
  change (p i j).gates + d + (p i j).gates = 2*k+d ∧ max (max (p i j).aux 0) (p i j).aux ≤ a
  exact ⟨by rw [(h i j).1]; omega, max_le (max_le (h i j).2 (Nat.zero_le _)) (h i j).2⟩

end Words
end Frodo.Security.SeedOnly.UniformGate.Arithmetic

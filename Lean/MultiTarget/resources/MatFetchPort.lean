import MatFetch

/-! An address names a particular bit of a particular oracle row. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins Assembly RewindAmplify
open GHS25.Selector QROM
namespace Fetch
variable {a : ℕ} {h : Tape p} {T : Table p}
open GHSFrodo

abbrev Location (p : Profile) := (Shared.Address p × Fin (rowBits p)) ⊕
  (Figure5QuantumCPA.Addr p × Fin (p.secBytes*8))

def bit (h : Tape p) (T : Table p) : Location p → Bool
  | .inl (x,j) => publicCode p (Shared.read T x) j
  | .inr (x,j) => privateCode p (h x) j

def t (x : Shared.Address p) (y : Bits (rowBits p)) : Header p :=
  ((x,y),(initial p 0).1.2)
def k (x : Figure5QuantumCPA.Addr p) (y : Bits (p.secBytes*8)) : Header p :=
  ((initial p 0).1.1,(x,y))

def copy (c i : Fin w) : Location p → List (Op p w)
  | .inl (x,j) => run c i .shared (t x (fun _ => false)) (.inl j)
  | .inr (x,j) => run c i .privateHash (k x (fun _ => false)) (.inr j)

theorem expand_pull (x : Shared.Address p) (y : Bits (rowBits p)) (u : Bits w) :
    Pull h T [.shared] (t x (wordXor y (publicCode p (Shared.read T x))),u) (t x y,u) := by
  intro ψ
  exact Shared.query_apply (UniformGate.viewT p w) (publicCode p) T ψ x y ((initial p 0).1.2,u)

theorem hash_pull (x : Figure5QuantumCPA.Addr p) (y : Bits (p.secBytes*8)) (u : Bits w) :
    Pull h T [.privateHash] (k x (wordXor y (privateCode p (h x))),u) (k x y,u) := by
  intro ψ
  let e := UniformGate.viewH p w
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : D (xorGate e (privateCode p) h ψ) =
      Reprogram.controlled (fun _ _ v => privateCode p v) h (D ψ) := by
    simp only [D,xorGate, Multiplex.relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun v : State (Basis _ _ _) => v (x,y,(initial p 0).1.1,u)) eq

theorem zero_xor (v : Bits w) : wordXor (fun _ => false) v = v := by
  funext j; simp [wordXor]

theorem self_xor (v : Bits w) : wordXor v v = fun _ => false := by
  funext j; simp [wordXor]

theorem copy_ok (c i : Fin w) (ne : c ≠ i) (j : Location p) (u : Bits w)
    (hu : u c = false) :
    Pull h T (copy c i j) ((initial p 0).1,u)
      ((initial p 0).1,if bit h T j then Local.flip i u else u) := by
  rcases j with ⟨x,j⟩ | ⟨x,j⟩
  · let v := publicCode p (Shared.read T x)
    refine run_ok c i ne .shared (t x (fun _ => false)) (t x v)
      (.inl j) u hu ?_ ?_
    · intro a; simpa only [v,self_xor] using expand_pull (h:=h) (T:=T) x v a
    · intro a; simpa only [v,zero_xor] using expand_pull (h:=h) (T:=T) x (fun _ => false) a
  · let v := privateCode p (h x)
    refine run_ok c i ne .privateHash (k x (fun _ => false)) (k x v)
      (.inr j) u hu ?_ ?_
    · intro a; simpa only [v,self_xor] using hash_pull (h:=h) (T:=T) x v a
    · intro a; simpa only [v,zero_xor] using hash_pull (h:=h) (T:=T) x (fun _ => false) a

/-- A row address deliberately omits the bit offset. The response lanes are
shared by every capture in the batch. -/
abbrev RowID (p : Profile) := Shared.Address p ⊕ Figure5QuantumCPA.Addr p

def rowOf : Location p → RowID p
  | .inl (x,_) => .inl x
  | .inr (x,_) => .inr x

def lane : Location p → ReplyPin p
  | .inl (_,j) => .inl j
  | .inr (_,j) => .inr j

def query (w : ℕ) : RowID p → Op p w
  | .inl _ => .shared
  | .inr _ => .privateHash

def request : RowID p → Header p
  | .inl x => t x (fun _ => false)
  | .inr x => k x (fun _ => false)

def reply (h : Tape p) (T : Table p) : RowID p → Header p
  | .inl x => t x (publicCode p (Shared.read T x))
  | .inr x => k x (privateCode p (h x))

theorem lane_reply (h : Tape p) (T : Table p) (i : Location p) :
    ReplyPin.get (reply h T (rowOf i)) (lane i) = bit h T i := by
  rcases i with ⟨x,j⟩ | ⟨x,j⟩ <;> rfl

theorem read_row (h : Tape p) (T : Table p) (r : RowID p) (u : Bits w) :
    Pull h T [query w r] (request r,u) (reply h T r,u) := by
  cases r with
  | inl x => simpa only [query,request,reply,self_xor] using
      expand_pull (h:=h) (T:=T) x (publicCode p (Shared.read T x)) u
  | inr x => simpa only [query,request,reply,self_xor] using
      hash_pull (h:=h) (T:=T) x (privateCode p (h x)) u

theorem erase_row (h : Tape p) (T : Table p) (r : RowID p) (u : Bits w) :
    Pull h T [query w r] (reply h T r,u) (request r,u) := by
  cases r with
  | inl x => simpa only [query,request,reply,zero_xor] using
      expand_pull (h:=h) (T:=T) x (fun _ => false) u
  | inr x => simpa only [query,request,reply,zero_xor] using
      hash_pull (h:=h) (T:=T) x (fun _ => false) u

/-- Enumerate only the offsets at this address. The layout may be any
bijection, including one interleaving the bits of different rows. -/
def destinations (e : Fin a ≃ Location p) : RowID p → Finset (Fin a)
  | .inl x => Finset.univ.image fun j : Fin (rowBits p) => e.symm (.inl (x,j))
  | .inr x => Finset.univ.image fun j : Fin (p.secBytes*8) => e.symm (.inr (x,j))

theorem mem_destinations (e : Fin a ≃ Location p) (r : RowID p) (i : Fin a) :
    i ∈ destinations e r ↔ rowOf (e i) = r := by
  cases r <;> simp only [destinations,Finset.mem_image,Finset.mem_univ,true_and,
    Equiv.symm_apply_eq]
  all_goals rcases e i with ⟨x,j⟩ | ⟨x,j⟩ <;> simp [rowOf,eq_comm]

theorem sum_destinations (e : Fin a ≃ Location p) (f : Fin a → ℕ) :
    (∑ r : RowID p, ∑ i ∈ destinations e r, f i) = ∑ i, f i := by
  have eq (r : RowID p) :
      destinations e r = Finset.univ.filter (fun i => rowOf (e i) = r) := by
    ext i
    simp only [mem_destinations,Finset.mem_filter,Finset.mem_univ,true_and]
  simp_rw [eq]
  exact Finset.sum_fiberwise_of_maps_to (g:=fun i => rowOf (e i))
    (fun _ _ => Finset.mem_univ _) f

theorem count_destinations (e : Fin a ≃ Location p) :
    ∑ r : RowID p, (destinations e r).card = a := by
  simpa using sum_destinations e (fun _ => 1)

end Fetch
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle

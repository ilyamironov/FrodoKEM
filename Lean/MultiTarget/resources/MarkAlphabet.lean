import MarkGate

/-! Every instruction in the marker is an X, CNOT or Toffoli on distinct
wires. Source variables may alias because each occurrence is first copied
to its own postorder position. The reverse half has the same property. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkGate
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Frodo.KEM (Profile)
open NormalForm.BitCircuit Structural.Control
open StructExpr (Good pins root build lut valid_compile location finish)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} {n k : ℕ}

def Elementary : AddressWire.Instr p n → Prop
  | .legacy (.localGate (.x _)) => True
  | .legacy (.localGate (.cx i t)) => i ≠ t
  | .legacy (.localGate (.ccx i j t)) => i ≠ t ∧ j ≠ t ∧ i ≠ j
  | _ => False

private abbrev atom (p : Profile) (g : Local (Header p) n) :=
  Elementary (p:=p) (.legacy (.localGate g))

private theorem pins_inj {B : StructExpr.Bank I n} (h : Good B) {i j r t : ℕ}
    (ij : i < j) (jr : j < r) (rt : r < t) (fit : t < B.cap) :
    Function.Injective (pins B i j r t) := by
  intro left right eq
  by_contra ne
  cases left <;> cases right <;> try contradiction
  all_goals simp only [pins] at eq
  all_goals exact h.inj _ _ (by omega) (by omega) (by omega) eq

private theorem postorder (p : Profile) {B : StructExpr.Bank I n} (h : Good B)
    (e : Expr I) (k : ℕ) (fit : root e k < B.cap) :
    ∀ g ∈ build B (Header p) e k, atom p g := by
  induction e generalizing k with
  | var i =>
    intro g hg
    simp only [build,List.mem_singleton] at hg
    subst g
    exact h.clear i k fit.le
  | bit b =>
    cases b <;> simp [build,atom,Elementary]
  | lut f a b c ha hb hc =>
    let i := root a k
    let j := root b (i+1)
    let r := root c (j+1)
    have ij : i < j := Nat.le_add_right _ _
    have jr : j < r := Nat.le_add_right _ _
    have stop : r+1 < B.cap := by
      simp only [r,j,i,root,Expr.size] at fit ⊢
      omega
    intro g hg
    simp only [build,List.mem_append,lut,List.mem_map] at hg
    rcases hg with ((ga|gb)|gc)|⟨u,hu,rfl⟩
    · exact ha k (show i < B.cap by omega) g ga
    · exact hb (i+1) (show j < B.cap by omega) g gb
    · exact hc (j+1) (show r < B.cap by omega) g gc
    · have inj := pins_inj h ij jr (lt_add_one r) stop
      have v := valid_compile f u hu
      cases u with
      | x => trivial
      | cnot => exact inj.ne v
      | toffoli => exact ⟨inj.ne v.1,inj.ne v.2.1,inj.ne v.2.2⟩

private theorem complete (p : Profile) {B : StructExpr.Bank I n} (h : Good B)
    (e : Expr I) (fit : root e 0 < B.cap) :
    ∀ g ∈ finish B (Header p) e, atom p g := by
  intro g hg
  simp only [finish,List.mem_append,List.mem_singleton,undo,List.mem_map,List.mem_reverse] at hg
  rcases hg with (fg|rfl)|⟨u,hu,rfl⟩
  · exact postorder p h e 0 fit g fg
  · exact h.far _ fit.le
  · have a := postorder p h e 0 fit u hu
    cases u <;> exact a

theorem elementary (p : Profile) (e : Expr I) (src : I → Fin n) (room : 3*e.size+2 ≤ k) :
    ∀ g ∈ code p e src room, Elementary g := by
  let B := location e (source k src) (target n k) (scratch n e room)
  have atPos (j : ℕ) (hj : j ≤ B.cap) : (B.pos j).val = n+j := by
    have lt : j < 3*e.size+2 := Nat.lt_succ_of_le hj
    simp only [B,location,dite_eq_left lt,scratch_val]
  have h : Good B := by
    constructor
    · intro i
      change source k src i ≠ target n k
      simp only [Ne,Fin.ext_iff,source_val,target_val]
      omega
    · intro i j hj
      change source k src i ≠ B.pos j
      simp only [Ne,Fin.ext_iff,source_val,atPos j hj]
      omega
    · intro j hj
      change B.pos j ≠ target n k
      have lt : j < 3*e.size+2 := Nat.lt_succ_of_le hj
      simp only [Ne,Fin.ext_iff,atPos j hj,target_val]
      omega
    · intro i j hi hj ne
      simp only [Ne,Fin.ext_iff,atPos i hi,atPos j hj,Nat.add_right_inj]
      exact ne
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact complete p h e (by simp [B,location,root]) v hv

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.MarkGate

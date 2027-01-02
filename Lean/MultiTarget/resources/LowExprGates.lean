import LowExpr
import MarkAlphabet

/-! Every physical operation in a depth-first tape uses distinct wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Frodo.KEM (Profile)
open NormalForm.BitCircuit Structural.Control
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {I : Type} {n : ℕ}

private abbrev atom (p : Profile) (g : Local (Header p) n) :=
  MarkGate.Elementary (p:=p) (.legacy (.localGate g))

private def Valid (p : Profile) (e : Expr I) := ∀ (src : I → Fin n) (dst : Fin n)
    (tmp : ℕ → Fin n), (∀ i, src i ≠ dst) →
    (∀ i j, j < 4 * height e → src i ≠ tmp j) →
    (∀ j, j < 4 * height e → tmp j ≠ dst) →
    (∀ i j, i < 4 * height e → j < 4 * height e → i ≠ j → tmp i ≠ tmp j) →
    ∀ g ∈ runAt (Header p) src e dst tmp, atom p g

private theorem valid_child {p : Profile} {B : StructExpr.Bank I n} (h : StructExpr.Good B)
    (k : ℕ) (hk : k < 3) (e : Expr I) (fit : 4 * height e + 3 ≤ B.cap)
    (ih : Valid (n:=n) p e) :
    ∀ g ∈ childCode (Header p) B k e, atom p g :=
  ih B.src (B.pos k) (fun j => B.pos (j+4)) (fun i => h.clear i k (by omega))
    (fun i j hj => h.clear i _ (by omega))
    (fun j hj => h.inj _ _ (by omega) (by omega) (by omega))
    (fun i j hi hj ne => h.inj _ _ (by omega) (by omega) (by omega))

private theorem valid_run (p : Profile) (e : Expr I) : Valid (n:=n) p e := by
  induction e with
  | var i =>
    intro src dst tmp d _ _ _ g hg
    simp only [runAt,List.mem_singleton] at hg
    subst g
    exact d i
  | bit b =>
    intro src dst tmp _ _ _ _
    cases b <;> simp [runAt,atom,MarkGate.Elementary]
  | lut f a b c ha hb hc =>
    intro src dst tmp d away far inj
    simp only [height] at away far inj
    let cap := 4 * max (height a) (max (height b) (height c)) + 3
    let B : StructExpr.Bank I n := ⟨src,dst,tmp,cap⟩
    have h : StructExpr.Good B := by
      refine ⟨d,?_,?_,?_⟩
      · intro i j hj; exact away i j (by change j ≤ cap at hj; unfold cap at hj; omega)
      · intro j hj; exact far j (by change j ≤ cap at hj; unfold cap at hj; omega)
      · intro i j hi hj ne
        change i ≤ cap at hi
        change j ≤ cap at hj
        unfold cap at hi hj
        exact inj i j (by omega) (by omega) ne
    let kids := childCode (Header p) B 0 a ++ childCode (Header p) B 1 b ++
      childCode (Header p) B 2 c
    have good : ∀ g ∈ kids, atom p g := by
      intro g hg
      simp only [kids,List.mem_append] at hg
      rcases hg with (ga|gb)|gc
      · exact valid_child h 0 (by decide) a (by dsimp [B,cap]; omega) ha g ga
      · exact valid_child h 1 (by decide) b (by dsimp [B,cap]; omega) hb g gb
      · exact valid_child h 2 (by decide) c (by dsimp [B,cap]; omega) hc g gc
    intro g hg
    change g ∈ kids ++ StructExpr.lut (Header p) (pin B.dst B.pos) f ++ undo kids at hg
    simp only [List.mem_append,StructExpr.lut,undo,List.mem_map,List.mem_reverse] at hg
    rcases hg with (hg|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩
    · exact good g hg
    · have hi := pin_inj h (by dsimp [B,cap]; omega)
      have v := StructExpr.valid_compile f u hu
      cases u with
      | x => trivial
      | cnot => exact hi.ne v
      | toffoli => exact ⟨hi.ne v.1,hi.ne v.2.1,hi.ne v.2.2⟩
    · have v := good _ hu
      cases u <;> exact v

theorem elementary (p : Profile) (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (4 * height e) → Fin n)
    (d : ∀ i, src i ≠ dst) (away : ∀ i j, src i ≠ tmp j) (far : ∀ j, dst ≠ tmp j)
    (inj : Function.Injective tmp) :
    ∀ g ∈ ((emit (Header p) e src dst tmp).map Op.localGate).map
      (AddressWire.Instr.legacy (p:=p)), MarkGate.Elementary g := by
  rw [emit_eq]
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hg
  refine valid_run p e src dst (extend e dst tmp) d ?_ ?_ ?_ u hu
  · intro i j h; rw [extend,dite_eq_left h]; exact away i _
  · intro j h; rw [extend,dite_eq_left h]; exact (far _).symm
  · intro i j hi hj ne
    rw [extend,dite_eq_left hi,extend,dite_eq_left hj]
    exact inj.ne (fun h => ne (congrArg Fin.val h))

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

import StructPortRoute
import Preservation

/-! Resource preservation for the two sparse table passes. The temporary
lookup-table bits are counted in the work width. Primitive operations use
no additional ancillary bits, even when run in reverse. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture Structural.Control Simulation
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {H I O : Type} {n k : ℕ} [Fintype O]

theorem Layer.primitive {F : O → Expr I} (L : Layer F n k) (H : Type) :
    ∀ g ∈ L.emit H, StructExpr.simple g := by
  intro g hg
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hg
  exact StructExpr.plain H (F j) L.src (L.dst j) (L.tmp ∘ L.mem j) g m

theorem path_primitive (H : Type) (q a b c : ℕ) :
    ∀ g ∈ path H q a b c, StructExpr.simple g := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact (split q a b c).primitive H g h
  · exact (merge q a b c).primitive H g h

theorem path_reverse_primitive (H : Type) (q a b c : ℕ) :
    ∀ g ∈ undo (path H q a b c), StructExpr.simple g := by
  intro g hg
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hg
  have z := path_primitive H q a b c u (List.mem_reverse.mp h)
  cases u <;> exact z

theorem price_eq {gs : List (Local H n)} (h : ∀ g ∈ gs, StructExpr.simple g) (a : ℕ) :
    cost a gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g l ih =>
    have s := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [cost] at s ⊢
    rw [List.map_cons,List.sum_cons,(h g (by simp) a).1,s,List.length_cons,add_comm]

theorem path_physical (p : Profile) (q a b c d : ℕ) :
    blockPhysical d ((path (Header p) q a b c).map Op.localGate) =
      (path (Header p) q a b c).length+1 ∧
    blockPhysical d ((undo (path (Header p) q a b c)).map Op.localGate) =
      (path (Header p) q a b c).length+1 := by
  rw [physical_eq,physical_eq,price_eq (path_primitive (Header p) q a b c),price_eq (path_reverse_primitive (Header p) q a b c)]
  simp only [undo,List.length_map,List.length_reverse,and_self]

variable {q a b c d : ℕ → ℕ}

theorem path_wires_poly (hq : Poly q) (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly fun i => width (q i) (a i) (b i) (c i) := by
  have v := (Poly.const 1).add hb
  have t := (Poly.const 2).mul (hq.mul ((ha.add hb).add (Poly.const 2)))
  have s := ((Poly.const 3).mul (routing hq ha hb)).add (Poly.const 2)
  simp only [width_eq]
  exact ((((ha.add v).add t).add v).add s).add hc

theorem path_length_poly (H : Type) (hq : Poly q) (ha : Poly a) (hb : Poly b) (_hc : Poly c) :
    Poly fun i => (path H (q i) (a i) (b i) (c i)).length :=
  ((Poly.const 78).mul (routing hq ha hb)).of_le fun _ => (path_budget H _ _ _ _ 0).1

theorem path_price_poly (H : Type) (hq : Poly q) (ha : Poly a) (hb : Poly b)
    (_hc : Poly c) (_hd : Poly d) :
    Poly fun i => cost (d i) (path H (q i) (a i) (b i) (c i)) :=
  ((Poly.const 78).mul (routing hq ha hb)).of_le fun i => (path_budget H _ _ _ _ (d i)).2

theorem path_physical_poly (p : Profile) (hq : Poly q) (ha : Poly a) (hb : Poly b)
    (hc : Poly c) (_hd : Poly d) :
    Poly fun i => blockPhysical (d i) ((path (Header p) (q i) (a i) (b i) (c i)).map Op.localGate) :=
  ((path_length_poly (Header p) hq ha hb hc).add (Poly.const 1)).of_le
    fun i => (path_physical p _ _ _ _ (d i)).1.le

theorem path_reverse_poly (p : Profile) (hq : Poly q) (ha : Poly a) (hb : Poly b)
    (hc : Poly c) (_hd : Poly d) :
    Poly fun i => blockPhysical (d i) ((undo (path (Header p) (q i) (a i) (b i) (c i))).map Op.localGate) :=
  ((path_length_poly (Header p) hq ha hb hc).add (Poly.const 1)).of_le
    fun i => (path_physical p _ _ _ _ (d i)).2.le
end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route

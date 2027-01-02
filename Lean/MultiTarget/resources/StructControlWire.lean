import StructControlPhase

/-! Coherently control a Hadamard, without any new phase constants. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open QuantumPuncture Local
open scoped Classical
open private Source.Translate.wire_formula from UniformTranslate
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 6000
variable {H : Type} {n : ℕ} [Fintype H]

def chain : List (Local H n) → Unitary (Core H n)
  | [] => LinearIsometryEquiv.refl ℂ _
  | g :: gs => g.run.trans (chain gs)

theorem chain_cat (xs ys : List (Local H n)) :
    chain (xs ++ ys) = (chain xs).trans (chain ys) := by
  induction xs with
  | nil => rfl
  | cons g xs ih => rw [List.cons_append,chain,ih]; rfl

def undo (xs : List (Local H n)) := xs.reverse.map Local.dagger

theorem chain_undo (xs : List (Local H n)) :
    chain (undo xs) = (chain xs).symm := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    rw [undo,List.reverse_cons,List.map_append,chain_cat,←undo,ih,chain,
      LinearIsometryEquiv.symm_trans,List.map_singleton,chain,Local.run_dagger]
    rfl

def slice (i : Fin n) (x : Core H n) (s : State (Core H n)) : State Bool :=
  WithLp.toLp 2 fun b => s (x.1,Function.update x.2 i b)

theorem at_wire (i : Fin n) (x : Core H n) (s : State (Core H n)) :
    slice i x s (x.2 i) = s x := by simp [slice]

theorem sliced (i : Fin n) (x : Core H n) (s : State (Core H n)) (U : Unitary Bool) :
    slice i x (Local.onWire i U s) = U (slice i x s) := by
  ext b
  change Local.onWire i U s (x.1,Function.update x.2 i b) = _
  rw [Source.Translate.wire_formula]
  simp only [Function.update_self,Function.update_idem]
  rfl

def turn (i : Fin n) : List (Local H n) :=
  [.tdg i,.tdg i,.had i,.t i,.had i,.t i,.t i]

theorem turn_eq (i : Fin n) (x : Core H n) (s : State (Core H n)) :
    slice i x (chain (turn i) s) = orient (slice i x s) := by
  have id (v : State (Core H n)) : LinearIsometryEquiv.refl ℂ _ v = v := rfl
  simp only [turn,chain,LinearIsometryEquiv.trans_apply,id,
    Local.run,sliced,orient,sqPhase]

def controlledH (c i : Fin n) : List (Local H n) :=
  turn i ++ [.cx c i] ++ undo (turn i)

theorem slice_cx (c i : Fin n) (ne : c ≠ i) (x : Core H n) (s : State (Core H n)) :
    slice i x ((Local.cx c i).run s) =
      if x.2 c then WithLp.toLp 2 (fun b => (slice i x s) (!b)) else slice i x s := by
  rw [Local.run,dite_eq_left ne]
  ext b
  change s (Local.toggle i (fun y => y.2 c) (x.1,Function.update x.2 i b)) = _
  by_cases h : x.2 c = true <;>
    simp [toggle,Function.update_of_ne ne,Local.flip,h,slice]

private theorem orient_inj : Function.Injective orient :=
  phaseOne.injective.comp (phaseOne.injective.comp (hadOne.injective.comp
    (phaseOne.injective.comp (hadOne.injective.comp
      (phaseOne.symm.injective.comp phaseOne.symm.injective)))))

theorem controlledH_apply (c i : Fin n) (ne : c ≠ i) (x : Core H n) (s : State (Core H n)) :
    chain (controlledH c i) s x = if x.2 c then (Local.had i).run s x else s x := by
  have hs : slice i x (chain (controlledH c i) s) =
      if x.2 c then slice i x ((Local.had i).run s) else slice i x s := by
    apply orient_inj
    rw [←turn_eq,controlledH,chain_cat,chain_cat,chain_undo,
      LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.trans_apply]
    change slice i x ((Local.cx c i).run (chain (turn i) s)) = _
    rw [slice_cx c i ne,turn_eq]
    split
    · rw [Local.run,sliced]
      ext b
      exact (orient_had _ _).symm
    · rfl
  have hv := congrArg (fun v : State Bool => v (x.2 i)) hs
  by_cases e : x.2 c = true <;> simpa only [e,Bool.false_eq_true,ite_true,ite_false,at_wire] using hv

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control

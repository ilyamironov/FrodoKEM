import PresentZero

/-! A reversible conjunction of complemented bits, including the empty test. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open AddressWire.Install (Moves)
open StructExpr (Goes)
open Structural.Control (undo)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {H : Type} {p : Profile} {n m : ℕ}
    {addr : Fin m → Fin (n+1)} {tmp : Fin (m+1) → Fin (n+1)}
    {flag : Fin (n+1)} (ok : Good addr tmp flag)

private theorem cc_step (H : Type) [Fintype H] (x : Word (n+1))
    {i j t : Fin (n+1)} (d : i ≠ t ∧ j ≠ t ∧ i ≠ j) :
    Goes ([.ccx i j t] : List (Local H (n+1))) x (put x t (x i && x j)) := by
  intro h s
  change (Local.ccx i j t).run s _ = _
  rw [Local.run,dite_eq_left d]
  exact toggle_put h _ _ (fun y => y.2 i && y.2 j) _ s

private def localRung (H : Type) (addr : Fin m → Fin (n+1))
    (tmp : Fin (m+1) → Fin (n+1)) (k : Fin m) : List (Local H (n+1)) :=
  [.x (addr k),.ccx (addr k) (tmp k.castSucc) (tmp k.succ),.x (addr k)]

private def up (H : Type) (addr : Fin m → Fin (n+1))
    (tmp : Fin (m+1) → Fin (n+1)) : List (Local H (n+1)) :=
  [.x (tmp 0)] ++ (List.finRange m).flatMap (localRung H addr tmp)

private theorem commute (x : Word (n+1)) {a t : Fin (n+1)} (d : t ≠ a) (z : Bool) :
    put (put x a true) t z = put (put x t z) a true := by
  funext i
  by_cases ha : i = a
  · subst i
    rw [other _ _ d.symm,put_here,put_here,other _ _ d.symm]
  by_cases ht : i = t
  · subst i
    rw [other _ _ d,put_here,put_here,other _ _ d]
  rw [other _ _ ht,other _ _ ha,other _ _ ha,other _ _ ht]

include ok in
private theorem rung_ok (H : Type) [Fintype H] (x : Word (n+1)) (k : Fin m) :
    Goes (localRung H addr tmp k) x
      (put x (tmp k.succ) ((!x (addr k)) && x (tmp k.castSucc))) := by
  have d : k.castSucc ≠ k.succ := fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val e)
  have mid := cc_step H (put x (addr k) true)
    ⟨(ok.above k k.succ).symm,ok.inj.ne d,(ok.above k k.castSucc).symm⟩
  rw [put_here,other _ _ (ok.above _ _),Bool.xor_true,commute x (ok.above _ _)] at mid
  exact ((StructExpr.flip H x (addr k)).cat mid).cat (StructExpr.flip H _ (addr k)).rev

private def test (x : Word (n+1)) (addr : Fin m → Fin (n+1)) (j : Fin (m+1)) : Bool :=
  decide (∀ k, k.val < j.val → x (addr k) = false)

private theorem test_all (x : Word (n+1)) (addr : Fin m → Fin (n+1)) :
    test x addr (Fin.last m) = decide (∀ k, x (addr k) = false) := by
  simp [test]

private theorem test_cast (x : Word (n+1)) (addr : Fin (m+1) → Fin (n+1)) (j : Fin (m+1)) :
    test x addr j.castSucc = test x (fun k : Fin m => addr k.castSucc) j := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,decide_eq_true_eq]
  constructor
  · exact fun h k => h k.castSucc
  · intro h k
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,Fin.val_castSucc]
      intro e
      omega
    | cast k => exact h k

private theorem test_next (x : Word (n+1)) (addr : Fin (m+1) → Fin (n+1)) :
    test x addr (Fin.last (m+1)) =
      ((!x (addr (Fin.last m))) && test x (fun k : Fin m => addr k.castSucc) (Fin.last m)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test_all,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · exact fun h => ⟨h _,fun k => h _⟩
  · rintro ⟨a,b⟩ k
    induction k using Fin.lastCases with
    | last => exact a
    | cast k => exact b k

include ok in
/-- The temporary at index j records the result on the first j address bits. -/
private theorem forward (H : Type) [Fintype H] (x : Word (n+1))
    (clean : ∀ j, x (tmp j) = false) :
    ∃ z, Goes (up H addr tmp) x z ∧
      (∀ r, (∀ j, r ≠ tmp j) → z r = x r) ∧
      (∀ j, z (tmp j) = test x addr j) := by
  induction m with
  | zero =>
    refine ⟨put x (tmp 0) true,?_,fun _ hr => other _ _ (hr 0),?_⟩
    · simpa [up] using StructExpr.flip H x (tmp 0)
    · intro j
      rw [show j = 0 by omega,put_here,clean]
      simp [test]
  | succ m ih =>
    let w : Fin m → Fin (n+1) := fun k => addr k.castSucc
    let t : Fin (m+1) → Fin (n+1) := fun j => tmp j.castSucc
    have prev : Good w t flag := {
      inj := fun _ _ e => Fin.castSucc_injective _ (ok.inj e)
      above := fun k j => ok.above k.castSucc j.castSucc
      off := fun k => ok.off k.castSucc
      far := fun j => ok.far j.castSucc }
    obtain ⟨mid,go,away,bits⟩ := ih prev (fun j => clean j.castSucc)
    have parts : up H addr tmp = up H w t ++ localRung H addr tmp (Fin.last m) := by
      simp only [up,List.finRange_succ_last,List.flatMap_append,List.flatMap_singleton,
        List.flatMap_map,List.append_assoc]
      rfl
    have d (j : Fin (m+1)) : tmp j.castSucc ≠ tmp (Fin.last (m+1)) :=
      ok.inj.ne (Fin.castSucc_ne_last j)
    rw [parts]
    refine ⟨_,go.cat (rung_ok ok H mid (Fin.last m)),?_,?_⟩
    · intro r hr
      rw [other _ _ (hr _)]
      exact away r (fun j => hr j.castSucc)
    intro j
    induction j using Fin.lastCases with
    | last =>
      change put mid (tmp (Fin.last (m+1)))
        ((!mid (addr (Fin.last m))) && mid (t (Fin.last m))) _ = _
      rw [put_here,away _ (fun j => (d j).symm),clean,Bool.false_xor,
        away _ (fun j => (ok.above _ j.castSucc).symm),bits,test_next]
    | cast j =>
      rw [other _ _ (show tmp j.castSucc ≠ tmp (Fin.last m).succ from d j),test_cast]
      exact bits j

include ok in
private theorem whole (H : Type) [Fintype H] (x y : Word (n+1))
    (clean : ∀ j, x (tmp j) = false)
    (away : ∀ r, r ≠ flag → y r = x r)
    (change : y flag = (x flag ^^ decide (∀ k, x (addr k) = false))) :
    Goes (up H addr tmp ++ [.cx (tmp (Fin.last m)) flag] ++ undo (up H addr tmp)) x y := by
  obtain ⟨u,go,fu,bu⟩ := forward ok H x clean
  obtain ⟨v,back,fv,bv⟩ := forward ok H y
    (fun j => (away _ (ok.far j).symm).trans (clean j))
  have copy := StructExpr.copy H u (ok.far (Fin.last m)).symm
  have eq : put u flag (u (tmp (Fin.last m))) = v := by
    funext i
    by_cases h : i = flag
    · subst i
      rw [put_here,fu _ ok.far,fv _ ok.far,change,bu,test_all]
    rw [other _ _ h]
    by_cases e : ∃ j, i = tmp j
    · obtain ⟨j,rfl⟩ := e
      rw [bu,bv]
      simp only [test,away _ (ok.off _).symm]
    have ne : ∀ j, i ≠ tmp j := fun j hj => e ⟨j,hj⟩
    rw [fu i ne,fv i ne,away _ h]
  rw [eq] at copy
  exact (go.cat copy).cat back.rev

private theorem undo_rungs (addr : Fin m → Fin (n+1)) (tmp : Fin (m+1) → Fin (n+1))
    (l : List (Fin m)) :
    undo (l.flatMap (localRung H addr tmp)) = l.reverse.flatMap (localRung H addr tmp) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons,undo,List.reverse_append,List.map_append,←undo,ih,
      List.reverse_cons,List.flatMap_append]
    rfl

private theorem down (addr : Fin m → Fin (n+1)) (tmp : Fin (m+1) → Fin (n+1)) :
    undo (up H addr tmp) = (List.finRange m).reverse.flatMap (localRung H addr tmp) ++
      [.x (tmp 0)] := by
  rw [up,undo,List.reverse_append,List.map_append,←undo,undo_rungs]
  rfl

include ok in
/-- The flag is XORed with the all-zero test. All other data, including
    each temporary wire, is restored on every clean input. -/
theorem zero_moves (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (clean : ∀ j, x.2.2 (tmp j) = false)
    (a : y.1 = x.1) (b : y.2.1 = x.2.1)
    (away : ∀ r, r ≠ flag → y.2.2 r = x.2.2 r)
    (change : y.2.2 flag = (x.2.2 flag ^^ decide (∀ k, x.2.2 (addr k) = false))) :
    Moves (Assembly.gate h T (AddressWire.run (zeroCode p addr tmp flag))) x y := by
  let ops := up (Header p) addr tmp ++ [.cx (tmp (Fin.last m)) flag] ++
    undo (up (Header p) addr tmp)
  have coding : zeroCode p addr tmp flag =
      (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    unfold ops
    rw [down]
    simp only [up,zeroCode,List.map_append,List.map_flatMap,List.append_assoc]
    rfl
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [b]
    exact whole ok (Header p) x.2.2 y.2.2 clean away change x.2.1 ψ
  rw [coding]
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [a]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present

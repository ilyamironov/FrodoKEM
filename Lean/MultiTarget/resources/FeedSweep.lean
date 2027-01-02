import FeedGates

/-! The same two work wires are used for every bit of the seed.
    The central sweep preserves both controls, all source bits and the
    other bits of the original address. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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

variable {H : Type} [Fintype H] {p : Profile} {n m : ℕ}
    {tag present valid t₁ t₂ : Fin (n+1)} {src dst : Fin m → Fin (n+1)}
    (ok : Good tag present valid t₁ t₂ src dst)

private theorem cc_step (H : Type) [Fintype H] (x : Word (n+1))
    {i j t : Fin (n+1)} (d : i ≠ t ∧ j ≠ t ∧ i ≠ j) :
    Goes ([.ccx i j t] : List (Local H (n+1))) x (put x t (x i && x j)) := by
  intro h s
  change (Local.ccx i j t).run s _ = _
  rw [Local.run,dite_eq_left d]
  exact toggle_put h _ _ (fun y => y.2 i && y.2 j) _ s

private def start (H : Type) (tag present valid t₁ t₂ : Fin (n+1)) :
    List (Local H (n+1)) :=
  [.x tag,.ccx present valid t₁,.ccx tag t₁ t₂]

private def prep (tag present valid t₁ t₂ : Fin (n+1)) (x : Word (n+1)) :=
  put (put (put x tag true) t₁ (x present && x valid)) t₂
    ((!x tag) && (x present && x valid))

include ok in
private theorem start_ok (H : Type) [Fintype H] (x : Word (n+1)) (h₁ : x t₁ = false) :
    Goes (start H tag present valid t₁ t₂) x (prep tag present valid t₁ t₂ x) := by
  have a := ok.work
  have b := ok.before
  have c := ok.low
  have d := ok.flags
  have ab := cc_step H (put x tag true)
    (show present ≠ t₁ ∧ valid ≠ t₁ ∧ present ≠ valid by omega)
  rw [other _ _ c.ne',other _ _ (c.trans d).ne'] at ab
  have fin := cc_step H (put (put x tag true) t₁ (x present && x valid))
    (show tag ≠ t₂ ∧ t₁ ≠ t₂ ∧ tag ≠ t₁ by omega)
  rw [other _ _ (a.trans b).ne',put_here,put_here,other _ _ (a.trans b).ne,
      h₁,Bool.false_xor,Bool.xor_true] at fin
  exact ((StructExpr.flip H x tag).cat ab).cat fin

include ok in
private theorem middle_ok (H : Type) [Fintype H] (is : List (Fin m)) (nd : is.Nodup)
    (x y : Word (n+1))
    (away : ∀ r, (∀ k ∈ is, r ≠ dst k) → y r = x r)
    (change : ∀ k ∈ is, y (dst k) = (x (dst k) ^^ (x t₂ && x (src k)))) :
    Goes (is.map (fun k => Local.ccx (H:=H) t₂ (src k) (dst k))) x y := by
  induction is generalizing x with
  | nil =>
    rw [show y = x from funext fun r => away r (by simp)]
    exact fun _ _ => rfl
  | cons k l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ht := ok.before.trans (ok.above k)
    have hd (j) := ((ok.below k).trans ok.flags).trans (ok.data j)
    have first := cc_step H x ⟨ht.ne,(hd k).ne',(ht.trans (hd k)).ne⟩
    refine first.cat (ih tail _ ?_ ?_)
    · intro r hr
      by_cases e : r = dst k
      · subst r; rw [put_here]; exact change k (by simp)
      rw [other _ _ e]
      exact away r (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro e hr)
    · intro j hj
      have hjk : dst j ≠ dst k := ok.inj.ne (fun e => fresh (e ▸ hj))
      rw [other _ _ hjk,other _ _ ht.ne,other _ _ (hd j).ne']
      exact change j (List.mem_cons_of_mem k hj)

private theorem prep_far (x : Word (n+1)) {r : Fin (n+1)}
    (a : r ≠ tag) (b : r ≠ t₁) (c : r ≠ t₂) :
    prep tag present valid t₁ t₂ x r = x r := by
  rw [prep,other _ _ c,other _ _ b,other _ _ a]

private theorem prep_same (x y : Word (n+1)) {r : Fin (n+1)}
    (f : y tag = x tag) (g : y present = x present) (j : y valid = x valid)
    (a : y t₁ = x t₁) (b : y t₂ = x t₂) (c : y r = x r) :
    prep tag present valid t₁ t₂ y r = prep tag present valid t₁ t₂ x r := by
  simp only [prep,put,Function.update_apply,f,g,j,a,b,c]

include ok in
private theorem whole (H : Type) [Fintype H] (x y : Word (n+1))
    (h₁ : x t₁ = false) (h₂ : x t₂ = false)
    (away : ∀ r, (∀ k, r ≠ dst k) → y r = x r)
    (change : ∀ k, y (dst k) = (x (dst k) ^^ (((!x tag) && (x present && x valid)) && x (src k)))) :
    Goes (start H tag present valid t₁ t₂ ++
      (List.finRange m).map (fun k => Local.ccx t₂ (src k) (dst k)) ++
      undo (start H tag present valid t₁ t₂)) x y := by
  have eq₁ := away t₁ (fun k => ((ok.work.trans ok.before).trans (ok.above k)).ne)
  have eq₂ := away t₂ (fun k => (ok.before.trans (ok.above k)).ne)
  have f := away tag (fun k => (ok.above k).ne)
  have g := away present (fun k => (ok.below k).ne')
  have j := away valid (fun k => ((ok.below k).trans ok.flags).ne')
  have en : prep tag present valid t₁ t₂ x t₂ = ((!x tag) && (x present && x valid)) := by
    rw [prep,put_here,other _ _ ok.work.ne',other _ _ ok.before.ne,h₂,Bool.false_xor]
  refine ((start_ok ok H x h₁).cat
    (middle_ok ok H _ (List.nodup_finRange m) _ _ ?_ ?_)).cat
      (start_ok ok H y (eq₁.trans h₁)).rev
  · intro r hr
    exact prep_same x y f g j eq₁ eq₂ (away r (fun k => hr k (List.mem_finRange k)))
  · intro k _
    have d := ok.above k
    have s := (ok.low.trans ok.flags).trans (ok.data k)
    have far {r : Fin (n+1)} (v : tag < r) (z : Word (n+1)) :
        prep tag present valid t₁ t₂ z r = z r :=
      prep_far z v.ne' ((ok.work.trans ok.before).trans v).ne' (ok.before.trans v).ne'
    rw [far d y,far d x,far s x,en]
    exact change k

include ok in
/-- The concrete list changes exactly the masked seed bits. Its two
    shared temporary bits and its tag are restored by the same circuit. -/
theorem bundle_moves (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (h₁ : x.2.2 t₁ = false) (h₂ : x.2.2 t₂ = false)
    (a : y.1 = x.1) (b : y.2.1 = x.2.1)
    (away : ∀ r, (∀ k, r ≠ dst k) → y.2.2 r = x.2.2 r)
    (change : ∀ k, y.2.2 (dst k) =
      (x.2.2 (dst k) ^^ (((!x.2.2 tag) && (x.2.2 present && x.2.2 valid)) && x.2.2 (src k)))) :
    Moves (Assembly.gate h T (AddressWire.run (bundle p tag present valid t₁ t₂ src dst))) x y := by
  let beginOps := start (Header p) tag present valid t₁ t₂
  let ops := beginOps ++ (List.finRange m).map (fun k => Local.ccx t₂ (src k) (dst k)) ++
    undo beginOps
  have coding : bundle p tag present valid t₁ t₂ src dst =
      (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    simp only [ops,List.map_append,List.map_map,Function.comp_def]
    rfl
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [b]
    exact whole ok (Header p) x.2.2 y.2.2 h₁ h₂ away change x.2.1 ψ
  rw [coding]
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [a]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed

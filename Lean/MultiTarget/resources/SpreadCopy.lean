import RoutePlace
import StructExprLut

/-! A selected row supplies a possible address. A clean temporary
    holds the conjunction of selection and occupancy, so an absent
    row contributes zero even when its payload bits are nonzero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open AddressWire.Install (Moves)
open StructExpr (Goes)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {n m : ℕ}

def transfer (p : Profile) (en first tag occ : Fin (n+1))
    (src dst : Fin m → Fin (n+1)) : List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.ccx first occ en)), .legacy (.localGate (.cx en tag))] ++
  (List.finRange m).map (fun k => .legacy (.localGate (.ccx en (src k) (dst k)))) ++
  [.legacy (.localGate (.ccx first occ en))]

structure Good (en first tag occ : Fin (n+1)) (src dst : Fin m → Fin (n+1)) : Prop where
  low : en < first
  before : first < tag
  tags : tag < occ
  above : ∀ k, tag < dst k
  below : ∀ k, dst k < occ
  data : ∀ k, occ < src k
  inj : Function.Injective dst

theorem transfer_length (p : Profile) (en first tag occ : Fin (n+1))
    (src dst : Fin m → Fin (n+1)) : (transfer p en first tag occ src dst).length = m+3 := by
  simp only [transfer,List.length_append,List.length_cons,List.length_nil,List.length_map,
    List.length_finRange]
  omega

variable {p : Profile} {en first tag occ : Fin (n+1)} {src dst : Fin m → Fin (n+1)}
    (ok : Good en first tag occ src dst)

theorem transfer_elementary (p : Profile) (ok : Good en first tag occ src dst) :
    ∀ g ∈ transfer p en first tag occ src dst, MarkGate.Elementary g := by
  have h := ok.low.trans ok.before
  have c : first ≠ en ∧ occ ≠ en ∧ first ≠ occ :=
    ⟨ok.low.ne',(h.trans ok.tags).ne',(ok.before.trans ok.tags).ne⟩
  intro g hg
  simp only [transfer,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hg
  rcases hg with ((rfl|rfl)|⟨k,_,rfl⟩)|rfl
  · exact c
  · exact h.ne
  · have ht := h.trans (ok.above k)
    have hs := (ok.below k).trans (ok.data k)
    exact ⟨ht.ne,hs.ne',(ht.trans hs).ne⟩
  · exact c

private theorem cc_step (H : Type) [Fintype H] (x : Word (n+1))
    {i j t : Fin (n+1)} (d : i ≠ t ∧ j ≠ t ∧ i ≠ j) :
    Goes ([.ccx i j t] : List (Local H (n+1))) x (put x t (x i && x j)) := by
  intro h s
  change (Local.ccx i j t).run s _ = _
  rw [Local.run,dite_eq_left d]
  exact toggle_put h _ _ (fun y => y.2 i && y.2 j) _ s

include ok in
private theorem sweep (H : Type) [Fintype H] (is : List (Fin m)) (nd : is.Nodup)
    (x y : Word (n+1))
    (away : ∀ r, (∀ k ∈ is, r ≠ dst k) → y r = x r)
    (change : ∀ k ∈ is, y (dst k) = (x (dst k) ^^ (x en && x (src k)))) :
    Goes (is.map (fun k => Local.ccx (H:=H) en (src k) (dst k))) x y := by
  induction is generalizing x with
  | nil =>
    rw [show y = x from funext fun r => away r (by simp)]
    exact fun _ _ => rfl
  | cons k l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ht := (ok.low.trans ok.before).trans (ok.above k)
    have hd (j) := (ok.below k).trans (ok.data j)
    have head := cc_step H x ⟨ht.ne,(hd k).ne',(ht.trans (hd k)).ne⟩
    refine head.cat (ih tail _ ?_ ?_)
    · intro r hr
      by_cases e : r = dst k
      · subst r; rw [put_here]; exact change k (by simp)
      rw [other _ _ e]
      exact away r (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro e hr)
    · intro j hj
      have hjk : dst j ≠ dst k := ok.inj.ne (fun e => fresh (e ▸ hj))
      rw [other _ _ hjk,other _ _ ht.ne,other _ _ (hd j).ne']
      exact change j (List.mem_cons_of_mem k hj)

include ok in
private theorem whole (H : Type) [Fintype H] (x y : Word (n+1)) (clean : x en = false)
    (away : ∀ r, r ≠ tag → (∀ k, r ≠ dst k) → y r = x r)
    (flag : y tag = (x tag ^^ (x first && x occ)))
    (change : ∀ k, y (dst k) = (x (dst k) ^^ ((x first && x occ) && x (src k)))) :
    Goes ([.ccx first occ en,.cx en tag] ++
      (List.finRange m).map (fun k => Local.ccx (H:=H) en (src k) (dst k)) ++
      [.ccx first occ en]) x y := by
  have h := ok.low.trans ok.before
  have c : first ≠ en ∧ occ ≠ en ∧ first ≠ occ :=
    ⟨ok.low.ne',(h.trans ok.tags).ne',(ok.before.trans ok.tags).ne⟩
  have fst := away first ok.before.ne (fun k => (ok.before.trans (ok.above k)).ne)
  have row := away occ ok.tags.ne' (fun k => (ok.below k).ne')
  have active : put x en (x first && x occ) en = (x first && x occ) := by
    rw [put_here,clean,Bool.false_xor]
  have start := (cc_step H x c).cat
    (StructExpr.copy H (put x en (x first && x occ)) h.ne)
  rw [active] at start
  have finish := cc_step H y c
  rw [fst,row] at finish
  refine (start.cat (sweep ok H _ (List.nodup_finRange m) _ _ ?_ ?_)).cat finish.rev
  · intro r hr
    by_cases e : r = tag
    · subst r
      rw [put_here,other _ _ h.ne',other _ _ h.ne',flag]
    rw [other _ _ e]
    have same := away r e (fun k => hr k (List.mem_finRange k))
    have eq := away en h.ne (fun k => (h.trans (ok.above k)).ne)
    simp only [put,Function.update_apply,eq,same]
  · intro k _
    have d := ok.above k
    have s := ok.tags.trans (ok.data k)
    rw [other _ _ (h.trans d).ne',other _ _ d.ne',other _ _ (h.trans d).ne',
      other _ _ h.ne,active,other _ _ s.ne',other _ _ (h.trans s).ne']
    exact change k

include ok in
theorem transfer_moves (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (clean : x.2.2 en = false) (bus : y.1 = x.1) (header : y.2.1 = x.2.1)
    (away : ∀ r, r ≠ tag → (∀ k, r ≠ dst k) → y.2.2 r = x.2.2 r)
    (flag : y.2.2 tag = (x.2.2 tag ^^ (x.2.2 first && x.2.2 occ)))
    (change : ∀ k, y.2.2 (dst k) =
      (x.2.2 (dst k) ^^ ((x.2.2 first && x.2.2 occ) && x.2.2 (src k)))) :
    Moves (Assembly.gate h T (AddressWire.run (transfer p en first tag occ src dst))) x y := by
  let ops : List (Local (Header p) (n+1)) := [.ccx first occ en,.cx en tag] ++
    (List.finRange m).map (fun k => .ccx en (src k) (dst k)) ++ [.ccx first occ en]
  have coding : transfer p en first tag occ src dst =
      (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    simp only [ops,transfer,List.map_append,List.map_map,Function.comp_def]
    rfl
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [header]
    exact whole ok (Header p) x.2.2 y.2.2 clean away flag change x.2.1 ψ
  rw [coding]
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [bus]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread

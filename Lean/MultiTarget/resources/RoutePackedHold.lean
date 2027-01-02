import RoutePackedRun

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}


/-! The physical query may retain the original private address throughout
the read, even outside G₂. The tag used in the correctness proof is local
to a spectator slice. Neither the operations nor their cost change. -/
namespace Hold
open Measured
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open QuantumSparseStorage (encode asTable sparseRead encode_update split_workspace SparseKet)
open Figure5MeasuredCompiler (compressedRead_sum)
open SparseDB (weight)
open Source (Wires)
variable (h : Tape p) (T : Table p)

theorem move (i : Option (Seed p)) (x : Wires p w) :
    stage ((QuantumDecapInstrument.Sequence.update (sourcePort h w) i).symm x) =
    (QuantumDecapInstrument.Sequence.update (targetPort (fun _ => h (x.1 0))) i).symm (stage x) := by
  rw [Measured.move]
  cases i with
  | none => rfl
  | some s =>
    change Route.plus (coding p) (s,h (tag p ((g₂ p w).address x))) (stage x) =
      Route.plus (coding p) (s,h (x.1 0)) (stage x)
    by_cases e : enabled (x.1 0)
    · have eq : tag p ((g₂ p w).address x) = x.1 0 := by
        let f := fun a : Figure5QuantumCPA.Addr p => (match a with
          | .inr (.inl x) => some x
          | _ => none).getD (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)
        change tag p (f (x.1 0)) = x.1 0
        rcases ha : x.1 0 with z|(z|z) <;> simp [ha,enabled] at e; rfl
      rw [eq]
    · unfold Route.plus stage
      split <;> first | contradiction | rfl

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "D" => DB (Derive p) (Seed p)
local notation "I" => Wires p w × D
variable (q : ℕ) (cx : Address (Derive p) a)

theorem cells (u : State I) (v : State (V p × D)) (x : Wires p w) (d : D)
    (hd : weight (x,d) ≤ q+1)
    (agree : ∀ y r, retain y = retain x → weight (y,r) ≤ q+2 → v (stage y,r) = u (y,r)) :
    Frame.gRead (targetPort (fun _ => h (x.1 0))) v (stage x,d) =
      Frame.gRead (sourcePort h w) u (x,d) := by
  rw [Frame.gRead_apply,Frame.gRead_apply,compressedRead_sum,compressedRead_sum]
  have addr : (targetPort (fun _ => h (x.1 0))).address (stage x) = (sourcePort h w).address x := rfl
  dsimp only
  rw [addr]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [← move]
  refine agree _ _ (stays h i x) ?_
  unfold SparseDB.weight
  dsimp only
  rw [encode_update]
  exact (split_workspace ..).trans (Nat.succ_le_succ hd)

variable {n : ℕ} (f : Fin (bankSize p q a) ↪ Fin n) (r : Tail p w → Bits n)

def placed (x : I) : Register p n :=
  Placement.put f (r (retain x.1))
    (Route.live q (fun _ => (retain x.1).1) cx (coding p) (stage x.1) (encode x.2))

theorem retains (x : I) : (placed q cx f r x).1.2.1 = x.1.1 0 := rfl

theorem local_read (u : State I) (t : State (Register p n))
    (agree : ∀ y, weight y ≤ q+2 → t (placed q cx f r y) = u y)
    (x : Wires p w) (d : D) (hd : weight (x,d) ≤ q+1) :
    gate h T (block (ops (p:=p) (q:=q) (a:=a) f)) t (placed q cx f r (x,d)) =
    Frame.gRead (sourcePort h w) u (x,d) := by
  let z := r (retain x)
  let s : State (Register p (bankSize p q a)) := WithLp.toLp 2 fun i => t (Placement.put f z i)
  let v : SparseKet (Derive p) (Seed p) (V p) :=
    WithLp.toLp 2 fun i => s (Route.live q (fun _ => x.1 0) cx (coding p) i.1 i.2)
  have ok := Placement.along h T f z (Route.query p q a (8*p.seedSEBytes)) s t (fun _ => rfl)
    (Route.live q (fun _ => x.1 0) cx (coding p) (stage x) (encode d))
  refine ok.trans ?_
  refine (Route.query_ok h T q (fun _ => x.1 0) cx (coding p) s v (fun _ _ _ => rfl)
    (stage x) (encode d) hd).trans ?_
  change asTable (sparseRead (targetPort (fun _ => h (x.1 0))) v) (stage x,d) = _
  rw [SparseDB.read_eq]
  apply cells h q u _ x d hd
  intro y b hs hb
  rw [←agree _ hb]
  unfold placed
  dsimp only
  rw [hs]
  rfl


/-- The query label on the main physical wires. No copy of the full
private address is needed in the auxiliary bank. The only redundant
address information is the G₂ key and its enable bit. -/
def panelView (y : Wires p w) : Register p (panel p a) :=
  let z := stage y
  ((z.2.1,y.1 0,z.2.2.1),concat (fun _ => false,concat (fun _ => false,
    concat (NormalForm.BitCircuit.wires (cx.encode z.1),Route.pad z.2.2.2.1 z.2.2.2.2))))

def stash (k : ℕ) (u : Fixed p w H) :=
  (view (a:=a) (q:=q) k u (fun _ => false)
    ((initial p 0).1,concat (fun _ : Fin (Source.Translate.spill p) => false,
      fun _ : Fin (signals p a) => false))).2

def mounted (k : ℕ) (u : Fixed p w H) (i : I) :=
  view k u (rowBank cx q i.2) (panelView cx i.1)

open Physical.Suffix Source.Translate

theorem mount (k : ℕ) (u : Fixed p w H) (i : I) :
    placed q cx (sideTwo p w q a H k) (fun _ => stash (a:=a) q k u) i =
      mounted q cx k u i := by
  have mapped (l : Lower p q a) :
      sideTwo p w q a H k (Route.ix (q+2) a (spill p) (Route.extra (spill p)) l) =
        ix p w q a H k (Packed.lower l) := by simp [sideTwo]
  apply Placement.put_eq
  · rfl
  · intro j
    obtain ⟨j,rfl⟩ := (Route.ix (q+2) a (spill p) (Route.extra (spill p))).surjective j
    erw [Route.live,Route.before,Route.at_ix]
    erw [mapped]
    rcases j with j|j|j|j|j|j <;>
      simp [mounted,view,Packed.lower,reserve,ix,panelView,low,high]
    all_goals first | rfl | exact (table_bits cx i.2 _).symm
  · intro j off
    obtain ⟨j,rfl⟩ := (ix p w q a H k).surjective j
    have exclude (l : Lower p q a) : Packed.lower l ≠ j := by
      have z := off (Route.ix (q+2) a (spill p) (Route.extra (spill p)) l)
      erw [mapped] at z
      exact fun e => z (congrArg (ix p w q a H k) e)
    rcases j with (j|j)|((j|j|j|j|(j|j|j)|(j|j)|j)|j) <;>
      simp [stash,mounted,view,panelView,ix,low,high]
    · obtain ⟨j,rfl⟩ := (tableOrder p q a).surjective j
      exact (exclude (.inr (.inr (.inl j))) rfl).elim
    · exact (exclude (.inl j) rfl).elim
    · exact (exclude (.inr (.inr (.inr (.inr (.inr j))))) rfl).elim

def atFrame (k : ℕ) (x : Label p w d) :=
  let i := (Control.visible _ _ d x).2
  mounted q cx k (backing w H x i.1.2.2.2) i

theorem no_retag (k : ℕ) (x : Label p w d) :
    (atFrame (H:=H) q cx k x).1.2.1 = (position cx w q H k x).1.2.1 := rfl

/-- Agreement at every output reached by the adaptive controller.
There is no conversion assumption. This is the query in the new
representation, without boot and inverse boot. -/
theorem at_frame (k : ℕ) (x : Label p w d) (hx : Physical.cost p w d x ≤ q+1)
    (v : State (Label p w d)) (t : State (Register p (size p w q a H k)))
    (ht : ∀ y, Physical.cost p w d y ≤ q+2 → t (atFrame q cx k y) = v y) :
    gate h T (block (core p w q a H k)) t (atFrame q cx k x) = Read.meaning h w d v x := by
  let read : Tail p w → Bits (size p w q a H k) :=
    fun z => stash (a:=a) q k (backing w H x z.2)
  let u : State I := WithLp.toLp 2 (fun i => v (Read.plug d x i))
  let b := (Control.visible _ _ d x).2
  have same (i : I) :
      placed q cx (sideTwo p w q a H k) read i = atFrame (H:=H) q cx k (Read.plug d x i) := by
    have recs : records (emptyEntry p w) H (Read.plug d x i) = records (emptyEntry p w) H x := by
      funext j; simp only [records,Read.plug_history]
    simp only [atFrame,backing,Read.plug_visible,recs]
    exact mount q cx k (backing w H x i.1.2.2.2) i
  have agree (i : I) (hi : weight i ≤ q+2) :
      t (placed q cx (sideTwo p w q a H k) read i) = u i := by
    rw [same]
    refine ht _ ?_
    unfold Physical.cost SparseDB.recordWeight
    rw [Function.comp_apply,Read.plug_visible]
    exact hi
  have go := local_read h T q cx (sideTwo p w q a H k) read u t agree b.1 b.2 hx
  have last := same b
  rw [show Read.plug d x b = x from plug_self x] at last
  rw [Read.meaning,Read.action,←last]
  exact go

end Hold
end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed

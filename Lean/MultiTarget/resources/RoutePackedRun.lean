import RoutePackedPins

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

open MatrixOracle.Fetch Source.Translate
open Physical.Suffix NormalForm.BitCircuit

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "D" => DB (Derive p) (Seed p)
variable (w q H k : ℕ) (h : Tape p) (T : Table p)

def before := Placement.lift (sideOne p w q a H k) (boot cx)
def core (p : Profile) (w q a H k : ℕ) :=
  Measured.ops (p:=p) (q:=q) (a:=a) (sideTwo p w q a H k)

def program := before cx w q H k ++ core p w q a H k ++ daggerBlock (before cx w q H k)

theorem converted (u : Fixed p w H) (t : TableWire p a q → Bool) (x : Source.Frame p) :
    Pull h T (before cx w q H k)
      (view k u t (entry p a x)) (view k u t (exit cx x)) := by
  let f := sideOne p w q a H k
  let v := (view k u t (entry p a x)).2
  have eq (b : Register p (panel p a)) :
      Placement.put f v (pad b false) = view k u t b :=
    Placement.put_eq _ _ _ _ rfl (sideOne_read k u t b) (sideOne_off k u t (entry p a x) b)
  intro ψ
  let s : State (Register p (localSize (panel p a))) := WithLp.toLp 2 (fun i => ψ (Placement.put f v i))
  rw [← eq,← eq]
  exact (Placement.along h T f v (boot cx) s ψ (fun _ => rfl) _).trans (boot_ok cx h T x s)

def backing (x : Label p w d) (z : Bits (w+1)) : Fixed p w H :=
  let m := (Control.visible _ _ d x).1
  let m₀ := Classical.arbitrary (Field p)
  ⟨z,fun _ => decide (m ≠ m₀),offset (bytes _ m₀) (bytes _ m),records (emptyEntry p w) H x⟩

def spectator (x : Label p w d) (s : Measured.Tail p w) :=
  let z : Source.Wires p w := (fun _ => s.1, fun _ _ => false, (initial p 0).1.1, s.2)
  (runView cx q k (backing w H x s.2) z (fun _ => none)).2

def rearranged (x : Label p w d) (i : Source.Wires p w × D) :=
  Measured.placed q cx (sideTwo p w q a H k) (spectator cx w q H k x) i

theorem decode (x : Label p w d) (i : Source.Wires p w × D) :
    rearranged cx w q H k x i =
      runView cx q k (backing w H x i.1.2.2.2) i.1 i.2 := by
  apply Placement.put_eq
  · rfl
  · exact sideTwo_read cx q k (backing w H x i.1.2.2.2) i.1 i.2
  · exact sideTwo_off cx q k _ _ _ _ _ rfl

def position (x : Label p w d) :=
  Physical.label cx q H (need p q a k) (Classical.arbitrary _) (emptyEntry p w) x

theorem source_position (x : Label p w d) (i : Source.Wires p w × D) :
    position cx w q H k (Read.plug d x i) = view k (backing w H x i.1.2.2.2)
      (rowBank cx q i.2) (entry p a (Source.view p w i.1).1) := by
  have recs : records (emptyEntry p w) H (Read.plug d x i) = records (emptyEntry p w) H x := by
    funext j
    simp only [records,Read.plug_history]
  simp only [position,Physical.label,Read.plug_visible,recs,Physical.extras,
    view,entry,Equiv.symm_apply_apply,concat_zero]
  rfl

theorem converted_plug (x : Label p w d) (i : Source.Wires p w × D) :
    Pull h T (before cx w q H k) (position cx w q H k (Read.plug d x i))
      (rearranged cx w q H k x i) := by
  rw [source_position,decode]
  exact converted cx w q H k h T (backing w H x i.1.2.2.2) (rowBank cx q i.2) (Source.view p w i.1).1

theorem plug_self {M I Y : Type} (z : Control.Space (M × I) Y d) :
    Read.plug d z (Control.visible _ _ d z).2 = z := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih z.2)

theorem run_at (x : Label p w d) (hx : Physical.cost p w d x ≤ q+1)
    (v : State (Label p w d)) (t : State (Register p (size p w q a H k)))
    (ht : ∀ i, Physical.cost p w d i ≤ q+2 → t (position cx w q H k i) = v i) :
    gate h T (block (program cx w q H k)) t (position cx w q H k x) =
      Read.meaning h w d v x := by
  let f := sideTwo p w q a H k
  let U := gate h T (block (before cx w q H k))
  let V := gate h T (block (core p w q a H k))
  let u : State (Source.Wires p w × D) := WithLp.toLp 2 (fun i => v (Read.plug d x i))
  let b := (Control.visible _ _ d x).2
  have agree (i : Source.Wires p w × D) (hi : SparseDB.weight i ≤ q+2) :
      U t (rearranged cx w q H k x i) = u i := by
    refine (converted_plug cx w q H k h T x i t).trans (ht _ ?_)
    unfold Physical.cost SparseDB.recordWeight
    rw [Function.comp_apply,Read.plug_visible]
    exact hi
  have output := converted_plug cx w q H k h T x b (U.symm (V (U t)))
  change U (U.symm _) _ = _ at output
  rw [LinearIsometryEquiv.apply_symm_apply,show Read.plug d x b = x from plug_self x] at output
  rw [program,HeaderGate.concat_gate,HeaderGate.concat_gate,dagger_run,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,Read.meaning,Read.action]
  refine output.symm.trans ?_
  exact Measured.local_read h T q cx f (spectator cx w q H k x) u (U t) agree b.1 b.2 hx

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed

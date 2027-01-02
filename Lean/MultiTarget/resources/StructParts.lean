import StructReadout
import StructAtom

/-! Discharge the assembly's three column obligations from individual
clock ticks and a readout bit. No dense extension occurs in the emitter. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}


open RewindAmplify
open QuantumPuncture.Rewind.Control (Tree Space blank build)
variable {I J M H Y : Type} [Fintype I] [Fintype Y] [Nonempty I] [Nonempty Y]
    {msg : H → J → M} {wt : Space I Y n → ℕ} {B : ℕ}
    (e : Layout wt B (Register p (w+1))) (h : Tape p) (T : Table p) (m : J → M)
    (t : Tree I J M Y H msg) (ψ : State I) (a : Pieces p w)

def Ready (q : ℕ) (b : Pass) : Prop :=
  b = .boot ∨ ∃ i : Fin q, b = .pre i.val ∨ b = .post i.val

/-- The live set is indexed by the pass and the position in that pass.
Only the input to each probe must cover every boundary column. -/
structure Checks (q d : ℕ) (L : Pass → ℕ → Space I Y n → Prop) (z : Y) : Prop where
  start : prepared (gate h T (block a.start)) (initial p _) =
    e.pack (blank z ψ n)
  entry : On (L .boot 0) (blank z ψ n)
  live : ∀ i : Fin q, ∀ x, wt x ≤ B → L (.pre i.val) 0 x ∧ L (.post i.val) 0 x
  step : ∀ b, Ready q b → ∀ j, j < d →
    Atom e h T (L b j) (L b (j+1)) ((tick t n b j).eval z) (a.step b j)
  read : ∀ i : Option (Fin q), ∀ x, wt x ≤ B → ∀ y,
    prepared (gate h T (block (a.read (i.map Fin.val)))) (e.label x) y ≠ 0 →
    (y ∈ probeBit p (a.out (i.map Fin.val)) ↔ test m t n (i.map Fin.val) x)

private theorem paired {A : Type} {C : Type*} (f : Fin q → A) (g : Fin q → C) (R : A → C → Prop)
    (hr : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (hr 0) (ih _ _ (fun i => hr i.succ))

variable {L : Pass → ℕ → Space I Y n → Prop}

theorem parts (unit : ‖ψ‖ = 1) (fit : t.Fits n q k) (clock : Within t d)
    {z : Y} (ok : Checks e h T m t ψ a q d L z) :
    BasisParts e h T m (QuantumPuncture.Rewind.Control.compile t fit ψ unit z).plan (parse w (emit a d q)) := by
  let sc := build z t n q k fit
  have same := passes z t fit clock
  have exactRun (b : Pass) (r : Ready q b) (v : State (Space I Y n)) (hv : On (L b 0) v) :
      gate h T (block (sweep (a.step b) d)) (e.pack v) = e.pack (QuantumPuncture.Rewind.Control.Structural.play z t n b d v) :=
    sweep_ok e h T _ _ _ d (ok.step b r) v hv
  rw [parsed]
  constructor
  · change prepared (gate h T (block (a.start ++ sweep (a.step .boot) d))) _ = _
    rw [initialized t fit clock, prepared, Arithmetic.Schedule.block_append]
    exact (congrArg (fun v => gate h T (block (sweep (a.step .boot) d)) v)
      ok.start).trans (exactRun .boot (Or.inl rfl) _ ok.entry)
  · change List.Forall₂ _ (List.ofFn (fun i => (sc.body i).probe))
      ((List.ofFn (fun i : Fin q => segment a d i.val)).map Assembler.cell)
    rw [List.map_ofFn]
    apply paired
    intro i
    refine ⟨?_,?_,?_⟩
    · intro x hx
      change gate h T (block (sweep (a.step (.pre i.val)) d)) _ =
        e.pack (((build z t n q k fit).body i).probe.prepare _)
      rw [← (same.2 i).1, ← e.single]
      exact exactRun _ (Or.inr ⟨i,Or.inl rfl⟩) _ (single_on x (ok.live i x hx).1)
    · intro x hx
      change gate h T (block (sweep (a.step (.post i.val)) d)) _ =
        e.pack (((build z t n q k fit).body i).probe.reference _)
      rw [← (same.2 i).2, ← e.single]
      exact exactRun _ (Or.inr ⟨i,Or.inr rfl⟩) _ (single_on x (ok.live i x hx).2)
    · intro x hx y hy
      refine (ok.read (some i) x hx y hy).trans ?_
      simp only [Option.map_some, Probe.layer, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((readouts m z t fit x).2 i).symm
  · intro x hx y hy
    exact (ok.read none x hx y hy).trans (readouts m z t fit x).1.symm
end
end Frodo.Security.SeedOnly.UniformGate.Routed

import QSetup

/-! A necessary condition for a common monitor, independent of the
one-pass marking experiment. Run only the reference gates, omit every
intermediate test and measure the decision. Agreement of the local
columns forces agreement of this second experiment too. -/
namespace Frodo.Security.SeedOnly.Assembly
open QuantumPuncture QuantumPuncture.Rewind SparseDB RewindAmplify
open Frodo Figure5Expansion PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
variable {p : Profile} {I K : Type} [Fintype I] [Fintype K] {w : I → ℕ} {B : ℕ}
variable {J M : Type} {e : Layout w B K} {h : Tape p} {T : Table p} {m : J → M}

def plain : List (Probe I J M) → State I → State I
  | [], x => x
  | a::as, x => plain as (a.reference (a.prepare x))

def steps (t : Tape p) (S : Table p) : List (Cell p K) → State K → State K
  | [], x => x
  | a::as, x => steps t S as (gate t S a.oracle (gate t S a.before x))

theorem forward {xs : List (Probe I J M)} {ys : List (Cell p K)}
    (ok : List.Forall₂ (Matches e h T m) xs ys)
    (safe : ∀ a ∈ xs, Safe w a) {n : ℕ} (bound : n + xs.length ≤ B)
    {v : State I} (hv : Within w n v) :
    steps h T ys (e.pack v) = e.pack (plain xs v) ∧ Within w B (plain xs v) := by
  induction ok generalizing n v with
  | nil => exact ⟨rfl,live_mono hv (by simpa using bound)⟩
  | @cons x y xs ys a _ ih =>
    simp only [List.length_cons] at bound
    have g := safe x List.mem_cons_self
    have hp := g.1.go _ _ hv
    have hr := g.2.go _ _ hp
    rw [steps,plain,a.1 _ (live_mono hv (by omega)),a.2.1 _ (live_mono hp (by omega))]
    exact ih (fun z hz => safe z (List.mem_cons_of_mem _ hz)) (by omega) hr

def measureScript (h : Tape p) (T : Table p) (s : Script p K) :=
  QROM.acceptMass s.event (gate h T s.decide
    (steps h T s.cells (prepared (gate h T s.boot) s.initial)))

def measurePlan (P : Public.Plan I J M) : ℝ :=
  QROM.acceptMass P.event (plain P.probes P.input)

theorem Compatible.forward_eq {P : Public.Plan I J M} {s : Script p K}
    (ok : Compatible e h T m P s) (safe : Prepared w P) (bound : P.probes.length ≤ B) :
    measureScript h T s = measurePlan P := by
  obtain ⟨hh,hv⟩ := forward ok.probes safe.2 (by simpa using bound : 0+P.probes.length ≤ B) safe.1
  rw [measureScript,measurePlan,ok.start,hh]
  have split := mass_split s.event (gate h T s.decide (e.pack (plain P.probes P.input)))
  rw [ok.decision _ hv,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    e.norm hv,e.norm (keep_live hv P.event)] at split
  exact add_right_cancel (split.trans (mass_split _ _).symm)

end
end Frodo.Security.SeedOnly.Assembly

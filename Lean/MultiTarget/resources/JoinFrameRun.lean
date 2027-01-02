import JoinFrame

/-! Interpret the controller on the extended register. The type of the
middle program is independent of the controller. Every loaded instruction
shares the same program, including the seeded and the ideal execution. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open AddressWire.Factory (Block)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option pp.maxSteps 430
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

private theorem cascade_fold {A K : Type} [Fintype K]
    (decode : A → Program p K) (xs : ℕ → A) (n : ℕ) :
    (List.ofFn (fun i : Fin n => xs i.val)).foldr
      (fun x rest => Program.seq (decode x) rest)
      (.block (.fixed (LinearIsometryEquiv.refl ℂ _))) =
    Free.cascade (fun i => decode (xs i)) n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,Free.cascade]
    exact congrArg (Program.seq (decode (xs 0))) (ih (fun i => xs (i+1)))

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "D" => placeWidth a sz j
local notation "D₁" => Route.width a sz j
local notation "reg" => AddressWire.Space p (D₁+1)
attribute [local irreducible] placeWidth Route.pool
variable (f : AddressWire.Mode p (Route.width a sz j))
    (m : Program p (AddressWire.Space p (Route.width a sz j+1)))
local notation "apply₀" => fun x => f (Route.lift a sz j x)

def runPair (x : Pair p D) : Program p reg :=
  .seq (.seq (apply₀ x.1) m) (apply₀ x.2)

def runPhase (xs : Phase p D) : Program p reg :=
  xs.foldr (fun x rest => Program.seq (runPair a sz j f m x) rest)
    (.block (.fixed (LinearIsometryEquiv.refl ℂ _)))

def lamp (i : Fin (D+1)) :=
  AddressWire.signal p (boardAt (dataBits p U) (pool p U) i)

def runProbe (i : Fin (D+1)) (x : Probe p D) : Assembly.Cell p reg :=
  ⟨runPhase a sz j f m x.1,apply₀ x.2.1,runPhase a sz j f m x.2.2,lamp a sz j i⟩

/-- Lift every parsed local address. The only change to the public layout
is the translation of its work wires past the shared marker workspace. -/
def run (x : Panel p D) (mode : AddressWire.Mode p D₁) (program : Program p reg) :
    Assembly.Script p reg where
  initial := (AddressWire.empty p,initial p (D₁+1))
  boot := .seq (mode (Route.lift a sz j x.init)) (runPhase a sz j mode program x.boot)
  cells := x.probes.map (runProbe a sz j mode program x.lamp)
  decide := mode (Route.lift a sz j x.tail)
  event := lamp a sz j x.lamp

theorem run_phase (mode pos : ℕ) :
    runPhase a sz j f m (phase a sz j z mode pos) =
      Reserve.pass a sz j z f m mode pos :=
  cascade_fold (runPair a sz j f m) (fun i => pair a sz j z [i,pos,mode]) (4*Q)

theorem run_probe (i : Fin (Q+Q)) :
    runProbe a sz j f m (indicator a sz j) (row a sz j z i.val) =
      Reserve.cell a sz j z f m i := by
  simp only [runProbe,row,run_phase,Reserve.cell,lamp]
  rfl

theorem run_panel :
    run a sz j (panel a sz j z) f m = Reserve.schedule a sz j z f m := by
  have rows : (List.ofFn fun i : Fin (Q+Q) => row a sz j z i.val).map
      (runProbe a sz j f m (indicator a sz j)) = List.ofFn (Reserve.cell a sz j z f m) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (run_probe a sz j z f m))
  simp only [run,panel,run_phase,rows,Reserve.schedule,lamp]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Frame

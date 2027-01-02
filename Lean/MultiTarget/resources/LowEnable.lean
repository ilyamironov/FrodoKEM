import LowDispatch

/-! Static CNOT guards on one spare selector wire. The parity calculation
is valid on arbitrary inputs. A well-formed pulse has just one tag set. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def tags : Kind → List (Fin 20)
  | .gate => [1,2,3,4,5,6,7,8]
  | .expand => [9]
  | .digest => [11]
  | .lanePost => [13]
  | .observe => [14]
  | .response => [17]
  | .saveReply => [18]
  | .restore => [19]

def parity (f : Fin 20 → Bool) : List (Fin 20) → Bool
  | [] => false
  | b :: bs => f b ^^ parity f bs

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
attribute [local irreducible] placeWidth

local notation "D" => placeWidth a sz j

def enable : Fin (D+1) :=
  scratch a sz j ⟨0,by
    have h := room p (widths j) (users j) (caps j) (a.uniform.time j)
    omega⟩

def guard (r : Kind) : List (AddressWire.Instr p (D+1)) :=
  (tags r).map fun b => .legacy (.localGate (.cx (Route.wire a sz j 0 (.op b)) (enable a sz j)))

theorem guard_elementary (r : Kind) : ∀ g ∈ guard a sz j r, MarkGate.Elementary g := by
  intro g hg
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
  exact (scratch_ne_wire a sz j _ 0 (.op b)).symm

theorem guard_length (r : Kind) : (guard a sz j r).length = (tags r).length :=
  List.length_map _

private theorem xor_sweep (H : Type) [Fintype H] {n : ℕ}
    (s : Fin 20 → Fin n) (t : Fin n) (apart : ∀ b, s b ≠ t)
    (bs : List (Fin 20)) (x : Word n) :
    StructExpr.Goes (bs.map (fun b => Local.cx (H:=H) (s b) t))
      x (put x t (parity (fun b => x (s b)) bs)) := by
  induction bs generalizing x with
  | nil =>
    rw [List.map_nil,parity,put_off]
    exact fun _ _ => rfl
  | cons b bs ih =>
    have same : (fun c => put x t (x (s b)) (s c)) = (fun c => x (s c)) :=
      funext fun c => other _ _ (apart c)
    specialize ih (put x t (x (s b)))
    rw [same,put_put] at ih
    exact (StructExpr.copy H x (apart b)).cat ih

theorem guard_moves (r : Kind) (h : Tape p) (T : Table p)
    (x : AddressWire.Space p (D+1)) :
    Moves (Assembly.gate h T (AddressWire.run (guard a sz j r))) x
      (x.1,x.2.1,put x.2.2 (enable a sz j)
        (parity (fun b => x.2.2 (Route.wire a sz j 0 (.op b))) (tags r))) := by
  let s := fun b => Route.wire a sz j 0 (.op b)
  let t := enable a sz j
  let ops := (tags r).map fun b => Local.cx (H:=Header p) (s b) t
  have apart (b : Fin 20) : s b ≠ t := (scratch_ne_wire a sz j _ 0 (.op b)).symm
  have coding : guard a sz j r = (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    simp only [ops,s,t,guard,List.map_map,Function.comp_def]
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 (x.2.1,put x.2.2 t (parity (fun b => x.2.2 (s b)) (tags r))) := by
    intro ψ
    rw [Structural.Control.block_eq]
    exact xor_sweep (Header p) s t apart (tags r) x.2.2 x.2.1 ψ
  rw [coding]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

theorem parity_tag {p : Profile} {w u : ℕ} (r : Kind) (o : Pulse.Output p w u) :
    parity (Pulse.Payload.hot (Pulse.Payload.parts o).op) (tags r) =
      decide (kind o = some r) := by
  cases o with
  | none => cases r <;> rfl
  | some v =>
    obtain ⟨op,_⟩ := v
    cases op with
    | gate l => cases l <;> cases r <;> rfl
    | _ => cases r <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

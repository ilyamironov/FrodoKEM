import ReaderLeafGatePlace
import ReaderLeafBits
import ReaderLeafHistoryMachine

/-! The only record values installed by the compiler are a blank
workspace with one measured bit, an extraction result, and a reply.
Their varying-width encodings have one work bank of variable length. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Physical QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d m : ℕ} {U C W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    [LinearOrder (Derive p)]

inductive Value (p : Profile)
  | observe (b : Bool)
  | select (v : Option (Derive p))
  | reply (v : Field p)
  deriving Fintype

def Value.entry (w : ℕ) : Value p → Entry p w
  | .observe b => .inl (.inl (Source.blank p w b))
  | .select v => .inl (.inr v)
  | .reply v => .inr v

def paper (work : Counter input d (fun n _ _ => W n)) (v : Value p) :
    Pattern input d (fun n => entryCode p (W n) (Value.entry (W n) v)) := by
  let c := Counter.const (input:=input) (d:=d)
  let single := fun b : Bool => Pattern.fixed (input:=input) (d:=d) (fun _ : Fin 1 => b)
  let cleared := (c (Source.frameWidth p)).add (work.add (c 1))
  let pad := Pattern.clear (c (8*p.secBytes))
  cases v with
  | observe b =>
    let fixed := Source.frameCode p (Source.view p 0 (Source.blank p 0 b)).1
    let frame := (Pattern.fixed (input:=input) (d:=d) fixed).join (Pattern.first work b)
    let rest := frame.join (Pattern.clear (c (1+addressWidth p)))
    exact (single false).join (((single false).join rest).join pad)
  | select v =>
    let rest := (Pattern.clear cleared).join (Pattern.fixed (Physical.optional (Physical.address p) v))
    exact (single false).join (((single true).join rest).join pad)
  | reply v =>
    let clear := Pattern.clear
      (M:=fun n => 1 + ((Source.frameWidth p+(W n+1)) + (1+addressWidth p)))
      ((c 1).add (cleared.add (c (1+addressWidth p))))
    exact (single true).join (clear.join (Pattern.fixed (bytes _ v)))

def delta (work : Counter input d (fun n _ _ => W n)) (v : Value p) :
    Pattern input d (fun n => Source.Adaptive.Observation.Record.Sparse.entry
      (Stage.empty p (W n)) (Value.entry (W n) v)) :=
  (paper work (.reply (Classical.arbitrary (Field p)))).xor (paper work v)

def readValue {v : ∀ n, X n → List ℕ → Value p}
    (work : Counter input d (fun n _ _ => W n)) (a : Read input d v) :
    BitsAt input d (fun n x r => bit (Source.Adaptive.Observation.Record.Sparse.entry
      (Stage.empty p (W n)) (Value.entry (W n) (v n x r)))) :=
  a.weaken.weaken.branchRead (body:=fun b n _ r =>
    bit (Source.Adaptive.Observation.Record.Sparse.entry
      (Stage.empty p (W n)) (Value.entry (W n) b)) (atReg 1 r))
    (fun b => (delta work.weaken.weaken b).cell (Counter.reg ⟨1,by omega⟩))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History

import LowSaveLayout
import FlatControl
import FlatIndex

/-! The save-reply row uses opcode bit 18 and clock bit 20 + i. Source
positions read the detector reply directly. The history and record
workspace form a separate contiguous interval. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open Mark.Route.Flat
open BitRecord (span)
open QuantumSparseStorage.SlotGates (addressWidth)
open private Mark.Route.Flat.pairPin_eq from FlatCtrlMap
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {n b m l : ℕ} {X : ℕ → Type} {input : ∀ j, X j → List Bool} {d : ℕ}

def replyReader (p : Profile) {w : ℕ → ℕ} {i : ∀ j, X j → List ℕ → ℕ}
    (W : Counter input d (fun j _ _ => w j)) (k : Counter input d i) :
    Read input d (fun j x r => getFormat (BitRecord.replyFormat p (w j)) (i j x r)) :=
  let a := 8*p.secBytes
  let head := Match.Layout.zeros (input:=input) (d:=d) (m:=a) (u:=fun _ => 1) (Counter.const 1)
  let size := (Counter.const (Source.frameWidth p)).add (W.add (Counter.const 1))
  let pad := Match.Layout.zeros (m:=a)
    (u:=fun n => 1+((Source.frameWidth p+(w n+1))+(1+addressWidth p)))
    ((Counter.const 1).add (size.add (Counter.const (1+addressWidth p))))
  let payload := Match.Layout.fixed (input:=input) (d:=d) (BitRecord.input a)
  (head.join (pad.join payload)).cell k

private theorem dataPin_eq (u : Place n m b l) (i : Fin (span m b l)) :
    (u.pins i).val = basePin m u.dest u.rows i.val := by
  refine Fin.addCases (m:=m) (n:=l*b + BitRecord.aux b) ?_ ?_ i
  · intro k
    rw [u.sel_at]
    simp [basePin]
  · intro k
    rw [u.rows_at]
    simp [basePin]

def numberAt (u : Place n m b l) (i : ℕ) :=
  pairPin (span m b l+2) (u.payload+18) (u.temp+1)
    (pairPin (span m b l) (u.payload+20+i) u.temp (basePin m u.dest u.rows))

theorem wire_eq (u : Place n m b l) (i : Fin l) (k : Fin (span m b l+2+2)) :
    (u.board.wires i k).val = numberAt u i.val k.val :=
  Mark.Route.Flat.pairPin_eq _ u.board.op u.board.tmp₁ _
    (Mark.Route.Flat.pairPin_eq u.pins (u.board.time i) u.board.tmp₀ _ (dataPin_eq u)) k

def physicalMap {m s dest rows base temp i : ∀ j, X j → List ℕ → ℕ}
    (m' : Counter input d m) (s' : Counter input d s)
    (dest' : Counter input d dest) (rows' : Counter input d rows) (base' : Counter input d base)
    (temp' : Counter input d temp) (idx : Counter input d i) :
    WireMap input d (fun j x r =>
      pairPin (s j x r+2) (base j x r+18) (temp j x r+1)
        (pairPin (s j x r) (base j x r+20+i j x r) (temp j x r)
          (basePin (m j x r) (dest j x r) (rows j x r)))) :=
  let f := fun j (x : X j) r => basePin (m j x r) (dest j x r) (rows j x r)
  let g := fun j (x : X j) r => pairPin (s j x r) (base j x r+20+i j x r) (temp j x r) (f j x r)
  let block : WireMap input d f := baseMap m' dest' rows'
  let time : WireMap input d g := pairMap (w:=f) s' ((base'.add (Counter.const 20)).add idx) temp' (@block)
  pairMap (w:=g) (s'.add (Counter.const 2)) (base'.add (Counter.const 18))
    (temp'.add (Counter.const 1)) (@time)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save

import FlatCtrlReader
import SelectWriteCommon
import RoutePrintPin

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine.Streaming PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Routed.Joint.Switch.Focus (missing rule)
local notation "fields₀" => Routed.Joint.Switch.Focus.fields
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open SelectWrite (Place)
open BitRecord (span)
variable {n b m l : ℕ}

/-- A gate in the source word uses the answer bus. Row and scratch
    addresses form a contiguous segment starting at the history base. -/
def basePin (m dest rows k : ℕ) :=
  if k < m then dest + k else rows + (k-m)

def pairPin (s a b : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  if k < s then f k else if k < s+1 then a else b

private theorem basePin_eq (u : Place n m b l) (i : Fin (span m b l)) :
    (u.pins i).val = basePin m u.dest u.rows i.val := by
  refine Fin.addCases (m:=m) (n:=l*b + BitRecord.aux b) ?_ ?_ i
  · intro k
    rw [u.sel_at]
    simp [basePin]
  · intro k
    rw [u.rows_at]
    simp [basePin]

private theorem pairPin_eq {s : ℕ} (v : Fin s → Fin n) (a b : Fin n) (f : ℕ → ℕ)
    (h : ∀ i, (v i).val = f i.val) (i : Fin (s+2)) :
    (SelectWrite.extra v a b i).val = pairPin s a.val b.val f i.val := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp [SelectWrite.extra,pairPin,h]
  · intro k
    have H : k = 0 ∨ k = 1 := by omega
    rcases H with rfl|rfl <;> simp [SelectWrite.extra,pairPin]

/-- The two nested controls occupy two additional pairs of pins. The
    embedding adds the routed marker workspace to every used address. -/
def physicalPin (off m s dest rows base temp i k : ℕ) : ℕ :=
  off + pairPin (s+2) (base+15) (temp+1)
    (pairPin s (base+20+i) temp (basePin m dest rows)) k

theorem physicalPin_eq (u : Place n m b l) (off : ℕ) (i : Fin l)
    (k : Fin (span m b l+2+2)) :
    off + (u.board.wires i k).val =
      physicalPin off m (span m b l) u.dest u.rows u.payload u.temp i.val k.val := by
  unfold physicalPin
  exact congrArg (off+·) (pairPin_eq _ u.board.op u.board.tmp₁ _
    (pairPin_eq u.pins (u.board.time i) u.board.tmp₀ _ (basePin_eq u)) k)

variable {X : ℕ → Type} {input : ∀ j, X j → List Bool}
    {d : ℕ} {s a b : ∀ j, X j → List ℕ → ℕ} {w : ∀ j, X j → List ℕ → ℕ → ℕ}

def baseMap (size : Counter input d s) (dest : Counter input d a) (rows : Counter input d b) :
    WireMap input d (fun j x r => basePin (s j x r) (a j x r) (b j x r)) :=
  fun k => (chooseWire (Read.lt k size.weaken) (dest.weaken.add k)
    (rows.weaken.add (k.sub size.weaken))).congr (by
      intros
      simp only [basePin,decide_eq_true_eq])

def pairMap (size : Counter input d s) (first : Counter input d a) (second : Counter input d b)
    (f : WireMap input d w) :
    WireMap input d (fun j x r => pairPin (s j x r) (a j x r) (b j x r) (w j x r)) :=
  fun k => (chooseWire (Read.lt k size.weaken) (f k)
    (chooseWire (Read.lt k (size.weaken.add (Counter.const 1))) first.weaken second.weaken)).congr (by
      intros
      simp only [pairPin,decide_eq_true_eq])

def physicalMap {off m s dest rows base temp i : ∀ j, X j → List ℕ → ℕ}
    (off' : Counter input d off) (m' : Counter input d m) (s' : Counter input d s)
    (dest' : Counter input d dest) (rows' : Counter input d rows) (base' : Counter input d base)
    (temp' : Counter input d temp) (idx : Counter input d i) :
    WireMap input d (fun j x r => physicalPin (off j x r) (m j x r) (s j x r) (dest j x r)
      (rows j x r) (base j x r) (temp j x r) (i j x r)) :=
  let f := fun j (x : X j) r => basePin (m j x r) (dest j x r) (rows j x r)
  let g := fun j (x : X j) r => pairPin (s j x r) (base j x r+20+i j x r) (temp j x r) (f j x r)
  let block : WireMap input d f := baseMap m' dest' rows'
  let time : WireMap input d g := pairMap (w:=f) s' ((base'.add (Counter.const 20)).add idx) temp' (@block)
  let op := pairMap (w:=g) (s'.add (Counter.const 2)) (base'.add (Counter.const 15))
    (temp'.add (Counter.const 1)) (@time)
  fun k => off'.weaken.add (op k)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat

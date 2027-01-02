import ReaderLayersIndexed

/-! Uniform header capture and restoration in a padded physical frame.
Both passes traverse the same fixed header order. The address of the
bank is computed from the live width and clock. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type} {zero : γ}

structure Frame where
  slots : ℕ
  spill : ℕ
  secret : ℕ
  derive : ℕ
  row : ℕ
  entry : ℕ
  headers : ℕ

namespace Frame
variable (a : Frame)

def flag (w : ℕ) := a.slots + (a.spill + (w+1))

def records (w q : ℕ) := a.flag w + 1 + a.secret + (2*(q+q)+a.derive+2)*a.row

def port (w q : ℕ) := a.records w q + (2*q)*(a.entry+w)

def room (w q : ℕ) := a.port w q + a.headers

variable {w q : Register X} (width : Counter input d w) (clock : Counter input d q)

def flagAt : Counter input d (fun n x r => a.flag (w n x r)) :=
  (Counter.const a.slots).add ((Counter.const a.spill).add (width.add (Counter.const 1)))

def recordsAt : Counter input d (fun n x r => a.records (w n x r) (q n x r)) :=
  let rows := (((Counter.const 2).mul (clock.add clock)).add (Counter.const a.derive)).add
    (Counter.const 2)
  (((a.flagAt width).add (Counter.const 1)).add (Counter.const a.secret)).add
    (rows.mul (Counter.const a.row))

def portAt : Counter input d (fun n x r => a.port (w n x r) (q n x r)) :=
  (a.recordsAt width clock).add (((Counter.const 2).mul clock).mul
    ((Counter.const a.entry).add width))

def roomAt : Counter input d (fun n x r => a.room (w n x r) (q n x r)) :=
  (a.portAt width clock).add (Counter.const a.headers)

end Frame

def capture (headers : List (ℕ × γ)) (start : ℕ) : List (Instruction γ) :=
  headers.map (fun j => (start+j.1,0,0,j.2))

def mounted (a : Frame) (headers : List (ℕ × γ)) (inv : γ → γ)
    (w q dst : ℕ) (xs : List (Layer γ)) (last : Layer γ) :=
  let h := capture headers (a.port w q)
  h ++ run inv last 0 dst (a.room w q) xs ++ h

variable [Fintype γ] {s w q t : Register X} {xs : Stack γ X} {last : Final γ X}

def captureAt (headers : List (ℕ × γ)) (start : Counter input d s) :
    Indexed input d zero (fun n x r => capture headers (s n x r)) := by
  induction headers with
  | nil => exact Indexed.nil
  | cons j rest ih =>
    exact (Indexed.single (start.add (Counter.const j.1))
      (Counter.const 0) (Counter.const 0) (Read.const j.2)).append ih

def Reader.mount (reader : Reader input d zero xs last) (a : Frame) (headers : List (ℕ × γ))
    (inv : γ → γ) (fixZero : inv zero = zero)
    (width : Counter input d w) (clock : Counter input d q) (dst : Counter input d t) :
    Indexed input d zero (fun n x r =>
      mounted a headers inv (w n x r) (q n x r) (t n x r) (xs n x r) (last n x r)) :=
  let h := captureAt (zero:=zero) headers (a.portAt width clock)
  let device := reader.compile inv fixZero (Counter.const 0) dst (a.roomAt width clock)
  (h.append device).append h

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming.Layers

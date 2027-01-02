import AddressFramePrint
import ReaderObsArithmetic
import PublicStackBind

/-! Assemble the five bodies directly from a tick stream and a detector
stream. Only source, width and size generators can inspect the input.
No lists of gates, probe tables or per-pass tapes are auxiliary inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Factory
open Frodo.KEM (Profile)
open Simulation UniformCircuit Routine.Streaming
open Binary (encode Listing Probe)
open Binary.Framing (atProbe)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
variable {p : Profile} {w d : ℕ}
variable {X : ℕ → Type} {input : ∀ i, X i → List Bool}
variable {W : ℕ → ℕ}

abbrev Block (p : Profile) (w : ℕ) := List (Instr p (w+1))

/-- The selector is run in each direction, exchanging its ports on
entry and exit. The instruction circuit itself is independent of phase,
probe number and tick number. -/
structure Core (p : Profile) (w : ℕ) where
  enter : Block p w
  leave : Block p w
  body : Block p w

def Core.around (b : Core p w) (s : Block p w) := b.enter ++ s ++ b.leave

def Core.tick (b : Core p w) (f r : Block p w) :=
  b.around f ++ b.body ++ b.around r

def sweep (s : ℕ → Block p w) (q : ℕ) :=
  (List.ofFn fun j : Fin (4*q) => s j.val).flatten

structure Image (p : Profile) (w : ℕ) where
  clock : ℕ
  signal : Fin (w+1)
  init : Block p w
  step : ℕ → ℕ → ℕ → Block p w
  detect : Option ℕ → Block p w

namespace Image
variable (l : Image p w)

def phase (mode j : ℕ) := sweep (l.step mode j) l.clock
def cell (j : ℕ) : Probe p w := ⟨l.phase 1 j, l.detect (some j), l.phase 2 j⟩
def listing : Listing p w where
  boot := l.init ++ l.phase 0 0
  probes := List.ofFn fun j : Fin (l.clock+l.clock) => l.cell j.val
  tail := l.detect none
  signal := l.signal

@[simp] theorem count : l.listing.probes.length = l.clock+l.clock := List.length_ofFn

theorem get (j : ℕ) : atProbe l.listing.probes j =
    if j < l.clock+l.clock then l.cell j else ⟨[],[],[]⟩ := by
  by_cases h : j < l.clock+l.clock
  · rw [ite_eq_left h, Binary.Framing.atProbe,List.getElem?_eq_getElem (by rw [count];exact h)]
    simp only [listing,List.getElem_ofFn,Option.getD_some]
  · rw [ite_eq_right h, Binary.Framing.atProbe,List.getElem?_eq_none (by rw [count];omega)]
    rfl
end Image

def guarded {b : ∀ i, X i → List ℕ → Bool} {out : ∀ i, X i → List ℕ → List Bool}
    (t : Read input d b) (s : Script input d out) :
    Script input d (fun i x r => if b i x r then out i x r else []) where
  program := t.program.bind fun k => if k then s.program else (Script.fixed (input:=input) (d:=d) ([] : List Bool)).program
  time i R := t.time i R + (s.time i R + (Script.fixed (input:=input) (d:=d) ([] : List Bool)).time i R)
  poly h := (t.poly h).add ((s.poly h).add ((Script.fixed (input:=input) (d:=d) ([] : List Bool)).poly h))
  correct i x ctx r R e h := by
    apply Box.first (t.correct i x ctx r R e h)
    cases b i x ctx
    · exact ((Script.fixed (input:=input) (d:=d) ([] : List Bool)).correct i x ctx r R e h).weaken (Nat.le_add_left _ _)
    · exact (s.correct i x ctx r R e h).weaken (Nat.le_add_right _ _)

def join {f g : ∀ i, X i → List ℕ → Block p (W i)}
    (a : Script input d (fun i x r => encode (f i x r)))
    (b : Script input d (fun i x r => encode (g i x r))) :
    Script input d (fun i x r => encode (f i x r ++ g i x r)) :=
  (a.append b).congr (by intros; rw [Binary.encode_append])

theorem encode_sweep (s : ℕ → Block p w) (q : ℕ) :
    (List.ofFn fun j : Fin (4*q) => encode (s j.val)).flatten = encode (sweep s q) := by
  unfold sweep
  generalize 4*q = n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,Fin.val_zero,Fin.val_succ,Binary.encode_append]
    exact congrArg (_ ++ ·) (ih (fun i => s (i+1)))

variable {img : ∀ i, X i → Image p (W i)}

structure Stream (input : ∀ i, X i → List Bool) (img : ∀ i, X i → Image p (W i)) where
  count : ∀ d, Counter input d (fun i z _ => (img i z).clock+(img i z).clock)
  ticks : ∀ d, Counter input d (fun i z _ => 4*(img i z).clock)
  signal : Counter input 0 (fun i z _ => (img i z).signal.val)
  init : Script input 0 (fun i z _ => encode (img i z).init)
  step : ∀ {d} (mode : ℕ) {v : ∀ i, X i → List ℕ → ℕ}, Counter input d v →
    Script input (d+2) (fun i z r => encode ((img i z).step mode (v i z r.tail.tail) (atReg 1 r)))
  detector : ∀ {d} (probe : Bool) {v : ∀ i, X i → List ℕ → ℕ}, Counter input d v →
    Script input d (fun i z r => encode ((img i z).detect (if probe then some (v i z r) else none)))

namespace Stream
variable (m : Stream input img)

def phase (mode : ℕ) {v : ∀ i, X i → List ℕ → ℕ} (pos : Counter input d v) :
    Script input d (fun i z r => encode ((img i z).phase mode (v i z r))) :=
  (Script.each (m.ticks d) (g:=fun i z r j => encode ((img i z).step mode (v i z r) j))
    (m.step mode pos) (by intros;rfl)).congr (fun _ _ _ _ => encode_sweep _ _)

def position (input : ∀ i, X i → List Bool) :=
  Counter.reg (input:=input) (d:=2) ⟨1,by decide⟩


def select (f : ∀ {w}, Probe p w → Block p w)
    (s : Script input 2 (fun i z r => encode (f ((img i z).cell (atReg 1 r)))))
    (empty : ∀ w, f (w:=w) ⟨[],[],[]⟩ = []) :
    Script input 2 (fun i z r => encode (f (atProbe (img i z).listing.probes (atReg 1 r)))) :=
  (guarded (Read.lt (position input) (m.count 2)) s).congr (by
    intro i z r _
    rw [Image.get]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · rw [empty];rfl)

def printers : Binary.Printers input (fun i z => (img i z).listing) where
  count := (m.count 0).congr (by intros;rw [Image.count])
  signal := m.signal
  boot := join (f:=fun i z _ => (img i z).init) (g:=fun i z _ => (img i z).phase 0 0)
    m.init (m.phase 0 (Counter.const 0))
  before := m.select (fun c => c.before) (m.phase 1 (position input)) (fun _ => rfl)
  test := m.select (fun c => c.test) (m.detector true (position input)) (fun _ => rfl)
  oracle := m.select (fun c => c.oracle) (m.phase 2 (position input)) (fun _ => rfl)
  tail := m.detector false (Counter.const 0)

theorem printed (i : ℕ) (z : X i) :
    let f := m.printers.uniform
    Binary.read p (W i) (f.machine.run i (input i z) (f.time i)).output = some (img i z).listing :=
  m.printers.from_input i z

end Stream
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Factory

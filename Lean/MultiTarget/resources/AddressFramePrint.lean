import AddressFrame
import AddressFrameMap
import StreamOfFn
import RoutePrintTransducer

/-! Compose binary block printers into a single framed schedule.
The loop supplies the probe index in register 1. The transducer
doubles payload bits and writes delimiters literally, with at most
four transitions per step of the underlying schedule script. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}
open UniformCircuit.Routine.Streaming (Script Counter atReg)

namespace Framing

abbrev Symbol := Bool ⊕ Bool

def bits : Symbol → List Bool
  | .inl b => [true,b]
  | .inr b => [b]

def payloadWord (xs : List Bool) : List Symbol := xs.map Sum.inl ++ [.inr false]

def probeWord (c : Probe p w) :=
  payloadWord (encode c.before) ++ payloadWord (encode c.test) ++ payloadWord (encode c.oracle)

def word (l : Listing p w) : List Symbol :=
  (natBits l.probes.length).map Sum.inr ++ (natBits l.signal.val).map Sum.inr ++
    payloadWord (encode l.boot) ++ l.probes.flatMap probeWord ++ payloadWord (encode l.tail)

theorem literals (xs : List Bool) : (xs.map Sum.inr).flatMap bits = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (b :: ·) ih

theorem payload_ok (xs : List Bool) : (payloadWord xs).flatMap bits = pack xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (fun t => true :: b :: t) ih

theorem probe_ok (c : Probe p w) : (probeWord c).flatMap bits = emitProbe c := by
  simp only [probeWord,List.flatMap_append,payload_ok]
  rfl

theorem probes_ok (cs : List (Probe p w)) :
    (cs.flatMap probeWord).flatMap bits = cs.flatMap emitProbe := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,List.flatMap_append,probe_ok,ih,List.flatMap_cons]

theorem word_ok (l : Listing p w) : (word l).flatMap bits = emit l := by
  simp only [word,List.flatMap_append,literals,payload_ok,probes_ok]
  rfl

def split : Transducer Unit Symbol Bool where
  start := ()
  update _ _ := ()
  output _ := bits
  width := 2
  fit _ b := by cases b <;> decide +revert

theorem split_ok (xs : List Symbol) : split.stream () xs = xs.flatMap bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (bits x ++ ·) ih

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}

def number {v : ∀ n, X n → List ℕ → ℕ} (a : Counter input d v) :
    Script input d (fun i z r => (natBits (v i z r)).map (Sum.inr (α:=Bool))) :=
  ((Script.cursor a [Sum.inr true]).append (Script.fixed [Sum.inr (α:=Bool) false])).congr (by
    intros
    rw [copies_single,natBits,List.map_append,List.map_replicate]
    rfl)

def block {out : ∀ n, X n → List ℕ → List Bool} (a : Script input d out) :
    Script input d (fun i z r => payloadWord (out i z r)) :=
  (a.recode (Sum.inl (β:=Bool))).append (Script.fixed [Sum.inr (α:=Bool) false])

def atProbe (cs : List (Probe p w)) (i : ℕ) := cs[i]?.getD ⟨[],[],[]⟩

theorem collect (cs : List (Probe p w)) :
    (List.ofFn (fun j : Fin cs.length => probeWord (atProbe cs j.val))).flatten =
      cs.flatMap probeWord := by
  rw [List.flatMap_def,← congrArg (List.map probeWord) (List.ofFn_get cs),List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  rw [atProbe,List.getElem?_eq_getElem j.isLt]
  rfl

end Framing

open Framing (atProbe probeWord word number)

variable {X : ℕ → Type} {W : ℕ → ℕ}
    {input : ∀ n, X n → List Bool} {l : ∀ n, X n → Listing p (W n)}

/-- No serialized listing or precomputed directory is provided to
these programs. The five scripts receive the same input as the two
counters. The three probe scripts run under the common index loop. -/
structure Printers (input : ∀ n, X n → List Bool) (l : ∀ n, X n → Listing p (W n)) where
  count : Counter input 0 (fun i z _ => (l i z).probes.length)
  signal : Counter input 0 (fun i z _ => (l i z).signal.val)
  boot : Script input 0 (fun i z _ => encode (l i z).boot)
  before : Script input 2 (fun i z r =>
    encode (atProbe (l i z).probes (atReg 1 r)).before)
  test : Script input 2 (fun i z r =>
    encode (atProbe (l i z).probes (atReg 1 r)).test)
  oracle : Script input 2 (fun i z r =>
    encode (atProbe (l i z).probes (atReg 1 r)).oracle)
  tail : Script input 0 (fun i z _ => encode (l i z).tail)

namespace Printers
variable (m : Printers input l)

def probes : Script input 0 (fun i z _ => (l i z).probes.flatMap probeWord) :=
  let body := ((Framing.block m.before).append (Framing.block m.test)).append (Framing.block m.oracle)
  (Script.each m.count (g:=fun i z _ j => probeWord (atProbe (l i z).probes j))
    body (by intros; rfl)).congr (fun i z r _ => Framing.collect _)

def script : Script input 0 (fun i z _ => word (l i z)) :=
  ((((number m.count).append (number m.signal)).append
    (Framing.block m.boot)).append m.probes).append (Framing.block m.tail)

def uniform : Uniform input (fun i z => emit (l i z)) :=
  let f := m.script.uniform.transduce Framing.split
  ⟨f.machine,f.time,f.polynomial,fun i z => by
    have h := f.generates i z
    change f.machine.emits i _ _ (Framing.split.stream () (word (l i z))) at h
    rw [Framing.split_ok,Framing.word_ok] at h
    exact h⟩

theorem time (i : ℕ) : m.uniform.time i = m.script.time i 0 * 4 := rfl

theorem from_input (i : ℕ) (z : X i) :
    let f := m.uniform
    read p (W i) (f.machine.run i (input i z) (f.time i)).output = some (l i z) := by
  intro f
  rw [(f.generates i z).2,read_emit]

end Printers
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary

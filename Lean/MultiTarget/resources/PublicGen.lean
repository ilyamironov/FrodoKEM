import PublicGenBinary
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! The shared address circuit of the compact probe and terminal reader.
The printer starts with only public input. The theorem about the binary
printer below is uniform in the input index for a fixed profile. The
stronger diagonal bound in PublicGenCost covers the digest loader. -/

private theorem fixed_size {f : ℕ → ℕ} (a : Unary f) : Good (fun i => i) (fun _ => a) :=
  ⟨Poly.size,Poly.const _,a.polynomial⟩

theorem fixed_input (x : Input) : Stable (fun i => i) (fun _ => x) :=
  ⟨fixed_size x.users,fixed_size x.caps,fixed_size x.work,fixed_size x.depth,
    Poly.const _,Poly.const _,Poly.const _,Poly.const _,Poly.const _⟩

namespace Address
open SynthReader (bits charge recover recover_bits tokens)
open Loader (input)
open Structural.Control StructPort.Route

variable (x : Input) [∀ i, NeZero (x.u i)]

def ops (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) :=
  WideRead.prefixOps (layout x i z)

def printer : Uniform (PacketBits x.p x.u x.c) (fun i z => bits (ops x i z)) :=
  (Binary.stream (program x) (reader x 0)).uniform

def limit (i : ℕ) := 78 * WideRead.addressCost x.p (x.u i)
def budget (i : ℕ) := SynthReader.cap x.p (Loader.width x i + 1) (limit x i)

def time (i : ℕ) :=
  let g := budget x i
  (printer x).time i + g * (4 * slot x.p (Loader.width x i) g) + (limit x i + 1)

def space (i : ℕ) :=
  let g := budget x i
  (printer x).space i (input x i) + g * slot x.p (Loader.width x i) g +
    (portWidth x.p + (Loader.width x i+1))

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))

theorem length : (ops x i z).length ≤ limit x i := by
  rw [ops,WideRead.prefixOps,List.length_map]
  exact ((WideRead.query x.p (x.w i) (x.u i)).length (WideRead.first (layout x i z)) _).trans
    (WideRead.query_cost ..).1

theorem physical (t : ℕ) :
    blockPhysical t (ops x i z) ≤ limit x i + 1 ∧ (block (ops x i z)).calls = 0 := by
  constructor
  · rw [ops,WideRead.prefixOps,physical_eq,price_eq
      ((WideRead.query x.p (x.w i) (x.u i)).plain (WideRead.first (layout x i z)) _)]
    exact Nat.succ_le_succ (((WideRead.query x.p (x.w i) (x.u i)).length _ _).trans
      (WideRead.query_cost ..).1)
  · rw [Program.weighted_calls]
    exact WideRead.Board.zero_local _

theorem from_packet :
    let f := printer x
    let stream := (f.machine.run i (serial true z) (f.time i)).output
    stream = bits (ops x i z) ∧
    recover x.p (Loader.width x i+1) (budget x i) stream =
      some (block (ops x i z),charge (ops x i z) (budget x i)) := by
  intro f stream
  have e : stream = bits (ops x i z) := (f.generates i z).2
  exact ⟨e, by rw [e]; exact (recover_bits _ (Nat.succ_pos _)
    (SynthReader.bits_le _ (length x i z))).1⟩

theorem charged (t : ℕ) :
    let f := printer x
    let xs := ops x i z
    let g := budget x i
    f.time i + charge xs g + blockPhysical t xs ≤ time x i ∧
      ∀ j ≤ f.time i, (f.machine.run i (serial true z) j).space +
        (tokens xs).length * slot x.p (Loader.width x i) g +
        (portWidth x.p + (Loader.width x i+1)) ≤ space x i := by
  intro f xs g
  obtain ⟨_,hp,hs⟩ := recover_bits xs (Nat.succ_pos _) (SynthReader.bits_le _ (length x i z))
  exact ⟨Nat.add_le_add (Nat.add_le_add_left hp _) (physical x i z t).1,fun _ hj =>
    Nat.add_le_add_right (Nat.add_le_add (f.space_bound i z (serial_exact true z).le hj) hs) _⟩

theorem polynomial : Poly (time x) ∧ Poly (space x) ∧ Poly (budget x) := by
  have h := fixed_input x
  have w : Poly fun i => Loader.width x i + 1 := Loader.width_poly h
  have b : Poly (limit x) :=
    (Poly.const 78).mul ((Poly.const _).mul (((Poly.const 2).mul
      ((h.users.value.mul (Poly.const 2)).add (Poly.const 1))).add (Poly.const 1)))
  have g : Poly (budget x) := SynthReader.cap_poly (P:=fun _ => x.p) w b (Poly.const _)
  have s : Poly fun i => slot x.p (Loader.width x i) (budget x i) :=
    (((Poly.const _).add ((Poly.const 3).mul w)).add (Poly.const 5)).add (g.add (Poly.const 1))
  have m := (printer x).space_poly (Loader.input_poly h)
  exact ⟨((printer x).polynomial.add (g.mul ((Poly.const 4).mul s))).add (b.add (Poly.const 1)),
    (m.add (g.mul s)).add ((Poly.const _).add w),g⟩

open Expr (K)

def decoded :=
  let f := printer x
  let stream := (f.machine.run i (serial true z) (f.time i)).output
  recover x.p (Loader.width x i+1) (budget x i) stream

variable (source : List (Source.Opcode x.p)) (fit : source.length ≤ x.q i)
  (j : Fin (SynthReader.Detector.count (x.q i)))

/-- Replace the entire address directory with the direct printer. The
preparation and decision images are still supplied to their readers. -/
def fetch := do
  let a ← (SynthReader.Detector.before (x.w i) (x.q i) (K x i) z source fit).read j
  let b ← decoded x i z
  let d ← (SynthReader.Detector.decisionBatch (x.w i) (x.q i) (K x i) z).read 0
  return (a.1,b.1,d.1)

theorem fetch_exact :
    fetch x i z source fit j =
      SynthReader.Detector.fetch (x.w i) (x.q i) (K x i) z source fit j := by
  have e : decoded x i z = some (block (ops x i z), charge (ops x i z) (budget x i)) :=
    (from_packet x i z).2
  rw [fetch,e,SynthReader.Detector.fetch,
    (SynthReader.Detector.addressBatch (x.w i) (x.q i) (K x i) z).correct]
  simp only [SynthReader.Batch.correct, Bind.bind, Option.bind, Option.pure_def,
    SynthReader.Detector.addressBatch,ops,layout]

end Address
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

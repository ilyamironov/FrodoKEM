import PublicTransformBoard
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
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Uniform binary generation of the reversible detector
transform for a fixed profile. The bound includes the packet machine,
decoding, and the local primitive gates of the generated circuit. -/
namespace Transform
open SynthReader (bits charge recover recover_bits tokens)
open Structural.Control StructPort.Route

variable (x : Input) [∀ i, NeZero (x.u i)] [∀ i, NeZero (x.c i)]

def ops (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) :=
  WideRead.Board.trOps (rack x i) z

def printer : Uniform (PacketBits x.p x.u x.c) (fun i z => bits (ops x i z)) :=
  (Binary.stream (program x) (reader x 0)).uniform

def limit (i : ℕ) := 6 * Shadow.totalSize x.p (x.u i) (x.c i) + 1
def budget (i : ℕ) := SynthReader.cap x.p (Loader.width x i + 1) (limit x i)

def time (i : ℕ) :=
  let g := budget x i
  (printer x).time i + g * (4 * slot x.p (Loader.width x i) g) + (limit x i + 1)

def space (i : ℕ) :=
  let g := budget x i
  (printer x).space i (Loader.input x i) + g * slot x.p (Loader.width x i) g +
    (portWidth x.p + (Loader.width x i+1))

variable (i : ℕ) (z : Packet x.p (x.u i) (x.c i))

omit [∀ i, NeZero (x.c i)] in
theorem length : (ops x i z).length ≤ limit x i :=
  WideRead.Board.transform_length (rack x i) z

omit [∀ i, NeZero (x.c i)] in
theorem physical (t : ℕ) :
    blockPhysical t (ops x i z) ≤ limit x i + 1 ∧ (block (ops x i z)).calls = 0 := by
  constructor
  · exact WideRead.Board.transform_cost (rack x i) z t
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
    ((Poly.const 6).mul (Expr.total.good h).value).add (Poly.const 1)
  have g : Poly (budget x) := SynthReader.cap_poly (P:=fun _ => x.p) w b (Poly.const _)
  have s : Poly fun i => slot x.p (Loader.width x i) (budget x i) :=
    (((Poly.const _).add ((Poly.const 3).mul w)).add (Poly.const 5)).add (g.add (Poly.const 1))
  have m := (printer x).space_poly (Loader.input_poly h)
  exact ⟨((printer x).polynomial.add (g.mul ((Poly.const 4).mul s))).add (b.add (Poly.const 1)),
    (m.add (g.mul s)).add ((Poly.const _).add w),g⟩

def decoded :=
  let f := printer x
  let stream := (f.machine.run i (serial true z) (f.time i)).output
  recover x.p (Loader.width x i+1) (budget x i) stream

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

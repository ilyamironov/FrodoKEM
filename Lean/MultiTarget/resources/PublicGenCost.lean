import PublicGenLoader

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
set_option maxHeartbeats 140000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Charge the actual printer, parser and primitive circuit on the
compact detector board. The packet length includes the entire public
cache. The bound on machine space holds at every intermediate step. -/
open SynthReader (bits tokens charge recover_bits)
open Structural.Control StructPort.Route
open Source.Adaptive.Readout.PackedDetector (A)
namespace Loader

variable (x : Input)

def input (i : ℕ) := inputSize x.p (x.u i) (x.c i) + x.u i * (x.p.n * (x.p.n * x.p.d))

def physical (i t : ℕ) :=
  x.u i * (x.p.secBytes * 8 + (2*localRate (portWidth x.p) + 4) +
    2*queryWork t (A x.p)) + 1

def time (i t : ℕ) :=
  let g := budget x i
  cost x i + g * (4 * slot x.p (width x i) g) + (Shadow.setup x.p t + physical x i t)

def work (i t : ℕ) :=
  Shadow.setup x.p t + (portWidth x.p + (width x i+1)) + (portWidth x.p + 1) +
    queryWork t (A x.p)

def space (i t : ℕ) :=
  let g := budget x i
  let b := cost x i
  (b+1) + 3*(i+input x i+3+2*b) + (symbolWidth Bool+1)*b +
    g * slot x.p (width x i) g + work x i t

theorem charged (i t : ℕ) [NeZero (x.u i)] (z : Packet x.p (x.u i) (x.c i)) :
    let f := printer x
    let xs := ops x i z
    let g := budget x i
    f.time i + charge xs g + (Shadow.setup x.p t + blockPhysical t xs) ≤ time x i t ∧
      ∀ j ≤ f.time i, (f.machine.run i (serial true z) j).space +
        (tokens xs).length * slot x.p (width x i) g +
        (Shadow.setup x.p t + (portWidth x.p + (width x i+1)) + (portWidth x.p+1) +
          Horner.scratch x.p (2*t)) ≤ space x i t := by
  intro f xs g
  obtain ⟨_,hp,hs⟩ := recover_bits xs (Nat.succ_pos _) (length x i z)
  have m := measurement x i
  have ht : f.time i ≤ cost x i := by unfold f; omega
  have hc : f.machine.states ≤ cost x i := by unfold f; omega
  refine ⟨Nat.add_le_add (Nat.add_le_add ht hp)
    (Nat.add_le_add_left (WideRead.Board.loader_price _ _ _ z t) _),?_⟩
  intro j hj
  have len : (serial true z).length ≤ input x i := (serial_exact true z).le
  have h := (f.machine.run_space i (serial true z) j).trans
    (f.machine.space_mono len (hj.trans ht))
  have hm := h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ hc) _) _)
  refine Nat.add_le_add (Nat.add_le_add hm hs) (Nat.add_le_add_left ?_ _)
  refine (Horner.scratch_bound _ _).trans ?_
  have e := UniformGate.hash_cost x.p t
  unfold A
  omega

variable {N D : ℕ → ℕ} {X : ℕ → Input}

theorem input_poly (h : Stable N X) : Poly fun i => input (X i) (N i) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have pk : Poly fun i => 8*(X i).p.pkBytes := hp.of_le fun i => by
    unfold portWidth Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra
    omega
  have ct : Poly fun i => 8*((X i).p.packedBytes 8 (X i).p.n + (X i).p.packedBytes 8 8) :=
    hp.of_le fun i => by
      unfold portWidth Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra
      omega
  have challenge := h.salt.add (h.out.add (h.out.add (ct.add h.out)))
  have u := h.users.value
  exact ((u.mul pk).add ((u.mul h.out).add (u.mul (h.caps.value.mul challenge)))).add
    (u.mul (h.n.mul (h.n.mul h.d)))

theorem width_poly (h : Stable N X) : Poly fun i => width (X i) (N i)+1 := by
  simp_rw [width,← Expr.detector_eq]
  exact (Expr.detector.good h).value

theorem polynomial (h : Stable N X) (ht : Poly D) :
    (Poly fun i => time (X i) (N i) (D i)) ∧
    (Poly fun i => space (X i) (N i) (D i)) ∧
    (Poly fun i => budget (X i) (N i)) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have hf : Poly fun i => (X i).p.secBytes * 8 := Param.field.poly h
  have ha : Poly fun i => A (X i).p := Param.hash.poly h
  obtain ⟨query,seed⟩ := finite_coins ht ha
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have four := Poly.const 4
  have size := width_poly h
  have init := seed.add ((ha.pow 3).add one)
  have info := (Poly.const 23).add (two.mul hp)
  have bound := ((three.mul size).add (Poly.const 6)).mul
    ((h.users.value.mul (hf.add (Poly.const 8))).add one)
  have g : Poly fun i => budget (X i) (N i) := bound.mul info
  have s := ((info.add (three.mul size)).add (Poly.const 5)).add (g.add one)
  have b := cost_poly h
  have per := (hf.add ((two.mul (localRate_poly hp)).add four)).add (two.mul query)
  have prim := (h.users.value.mul per).add one
  have phys := ((init.add (hp.add size)).add (hp.add one)).add query
  have head := ((h.users.index.add (input_poly h)).add three).add (two.mul b)
  have mem := ((b.add one).add (three.mul head)).add ((Poly.const (symbolWidth Bool+1)).mul b)
  exact ⟨(b.add (g.mul (four.mul s))).add (init.add prim), (mem.add (g.mul s)).add phys, g⟩

end Loader
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

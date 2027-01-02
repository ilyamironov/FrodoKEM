import WidePrintRows

/-! Each coefficient in this proof of polynomial growth is independent
of the security profile. In particular the static control for the field
multiplier, the copy loop and every literal lane is charged. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
open UniformCircuit.Routine
open Streaming.Box (Unary states many states_done states_seq stepCost_poly sizeCap dispatchCap
  duplicateCost fieldTable fieldCost)
open Streaming.Script (loopStates loopTime)
open Layer (countTime loopCap fixedCost)
open Diagonal (Good)
open Demand.Binary (keyWidth)
namespace Varying

variable {U W : ℕ → ℕ → ℕ} {N R M S K : ℕ → ℕ} {P : ℕ → Profile}
  {a : ∀ i, Unary (W i)} {b : ∀ i, Unary (U i)}

theorem many_states (s : ℕ) :
    (many (α:=Bool) 4 s).states = s * (Streaming.Box.push (α:=Bool) 4 true).states + 1 := by
  induction s with
  | zero => rw [many,states_done,zero_mul,zero_add]
  | succ s ih => rw [many,states_seq,ih,Nat.succ_mul];omega

theorem table (hs : Poly S) (hb : Good N b) :
    Poly (fun i => sizeCap (b i).machine.states (S i)) := by
  have arm : Poly (fun i => (many (α:=Bool) 4 (S i)).states) := by
    simp_rw [many_states]
    exact (hs.mul (Poly.const _)).add (Poly.const _)
  have dispatch : Poly (fun i => dispatchCap (S i)) :=
    (Poly.const _).add ((Poly.const 3).mul ((Poly.const _).add
      ((Poly.const 3).mul (arm.add (Poly.const 2)))))
  exact (Poly.const _).add ((Poly.const 3).mul
    ((((hb.control.add (Poly.const 1)).mul (Poly.const 9)).mul dispatch).add (Poly.const _)))

theorem count (hs : Poly S) (hb : Good N b) (r : Poly R) :
    Poly (fun i => countTime (b i) (S i) (N i) (R i)) := by
  have k := hb.clock
  have q := hs.mul hb.value
  have z := (((((((hb.index.add r).add ((Poly.const 2).mul k)).add
    (((Poly.const 2).mul hs).mul k)).add hs).add (Poly.const 7)).add q).add
    (Poly.const (2*0)))
  have e := z.add (Poly.const 1)
  have v := (Poly.const 5).mul z
  have t := stepCost_poly ((Poly.const 2).mul z)
  exact ((((Poly.const 30).mul e).add
    ((hb.index.mul ((Poly.const 1000).mul e)).add ((Poly.const 10000).mul e))).add
    (((k.mul t).add (Poly.const 1)).add
      ((v.mul ((Poly.const 50).mul (v.add (Poly.const 1)))).add (Poly.const 1)))).add q

theorem controls (k : Poly K) (m : Poly M) :
    Poly (fun i => loopStates (K i) (M i)) :=
  k.add ((Poly.const _).add ((Poly.const _).add
    ((Poly.const _).add ((Poly.const 2).mul (m.add (Poly.const _))))))

theorem time (k : Poly K) (r : Poly R) (m : Poly M) :
    Poly (fun i => loopTime (K i) (R i) (M i)) := by
  have e := ((((Poly.const 2).mul k).add (Poly.const 2)).add r).add (Poly.const 1)
  exact k.add (((Poly.const 100).mul e).add
      ((k.mul (((Poly.const 3000).mul e).add m)).add (((Poly.const 1000).mul e).mul e)))

theorem repeated (hs : Poly S) (hb : Good N b) (r : Poly R) (m : Poly M) :
    Poly (fun i => loopCap (b i) (S i) (N i) (R i) (M i)) :=
  ((Poly.const 2).mul (controls (table hs hb) m)).add
    ((Poly.const 2).mul (time (count hs hb r) r m))

theorem key (hp : Poly fun i => portWidth (P i)) (n : Poly N) (r : Poly R) :
    Poly (fun i => keyPrice (P i) (N i) (R i)) := by
  have w : Poly (fun i => keyWidth (P i)) := by
    apply hp.of_le
    intro i
    unfold keyWidth portWidth Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra
    omega
  have one := Poly.const 1
  have two := Poly.const 2
  have fixed : Poly (fun i => fieldTable (keyWidth (P i))) :=
    (Poly.const _).add ((Poly.const _).add (((Poly.const _).add
      (two.mul ((w.add one).add (Poly.const _)))).add (two.mul ((w.add one).add one))))
  have R2 := (r.add one).add one
  have k := (((Poly.const 100).mul R2).add
    (two.mul (R2.mul ((Poly.const 2000).mul R2)))).add r
  have z := ((((n.add one).add (k.mul w)).add (two.mul k)).add one).add r
  have t := k.add ((n.add one).add ((k.add one).mul
    ((Poly.const 500).mul ((z.add w).add one))))
  exact ((((two.mul ((Poly.const 23).add (two.mul hp))).add (Poly.const 8)).add
    (Poly.const _)).add fixed).add t

theorem field (hp : Poly fun i => portWidth (P i)) : Poly fun i => fieldWidth (P i) := by
  apply hp.of_le
  intro i
  unfold portWidth fieldWidth
  omega

theorem skip (hp : Poly fun i => portWidth (P i)) (hb : Good N b) (r : Poly R) :
    Poly (fun i => skipPrice (P i) (b i) (N i) (R i)) := by
  have hf := field hp
  have one := Poly.const 1
  have two := Poly.const 2
  have L := (hf.mul ((Poly.const 23).add (two.mul hp))).add one
  have R2 := (r.add one).add one
  have k := (((Poly.const 100).mul R2).add
    (two.mul (R2.mul ((Poly.const 2000).mul R2)))).add r
  have c := (controls (table hf hb) (Poly.const 4)).add
    (time (count hf hb r) r (Poly.const 4))
  exact ((controls (Poly.const _) L).add (time k r L)).add c

theorem literals (hp : Poly fun i => portWidth (P i)) (s : Poly S) :
    Poly (fun i => fixedCost (P i) (S i)) :=
  (Poly.const 2).mul (((s.mul ((Poly.const 23).add
    ((Poly.const 2).mul hp))).add s).add (Poly.const 2))

theorem perRow (hp : Poly fun i => portWidth (P i))
    (ha : Good N a) (hb : Good N b) (r : Poly R) :
    Poly (fun i => rowPrice (P i) (a i) (b i) (N i) (R i)) := by
  have hf := field hp
  have one := Poly.const 1
  have z := Diagonal.fixed hp 0
  have l := Diagonal.fixed hp 1
  have h := Diagonal.fixed hp 2
  have move := (literals hp (one.add hp)).add (ha.loop 1 r l)
  have head := move.add (repeated hf hb r l)
  have x := (head.add l).add l
  have req := (x.add ((head.add (key hp ha.index r)).add l)).add x
  have tap := (((move.add (literals hp hf)).add (skip hp hb r)).add l).add l
  exact (((req.add h).add ((hf.mul tap).add z)).add h).add req

theorem full (hp : Poly fun i => portWidth (P i))
    (ha : Good N a) (hb : Good N b) (r : Poly R) :
    Poly (fun i => fixedCost (P i) (tokenCap (P i)) + bankPrice (P i) (a i) (b i) (N i) (R i)) :=
  (literals hp (hp.mul (hp.add (Poly.const 3)))).add
    (hb.loop 1 r (perRow hp ha hb (hb.register 1 r)))

end Varying
end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print

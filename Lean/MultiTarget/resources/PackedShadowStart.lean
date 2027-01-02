import PackedShadowBoot

/-! Execute and price the parsed initialization and detector together.
For an arbitrary supplied column the detector alone has the same query
budget. Program.same charges both passes of every amplification round. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

open SHAKEMatrix GHS25.Selector GHSFrodo
variable (z : Packet p u c) (w : ℕ)

def startOps := boot z w ++ ops z w

def experiment (fresh : Bool) :=
  (parse (width z w) (Placement.tokens (if fresh then startOps z w else ops z w))).boot

theorem experiment_calls (fresh : Bool) :
    (experiment z w fresh).calls = 2*u := by
  rw [experiment,Placement.parsed]
  cases fresh
  · exact calls z w
  · change (block (boot z w ++ ops z w)).calls = _
    rw [Program.weighted_calls,Placement.cat_calls,← Program.weighted_calls,← Program.weighted_calls,
      (boot_price z w 0).1,calls,Nat.zero_add]

def signal (fresh : Bool) (x : Register p w) :=
  (experiment z w fresh).monitor (if fresh then initial p _ else before z x)
    (probeBit p (Fin.last (width z w)))

theorem coins_exact (fresh : Bool) (x : Register p w) (mode : Public.Mode) (T : Table p) :
    mean (flat (Coins p (Program.total mode (2*u)))) (fun c =>
      Hybrid.win ((signal z w fresh x (PrivateCoins.eval c)).output T mode)) =
    mean (flat (PrivateCoins.Tape p)) (fun h =>
      Hybrid.win ((signal z w fresh x h).output T mode)) := by
  exact (experiment z w fresh).same _ _ T _ (experiment_calls z w fresh).le mode

theorem blank_run [NeZero u] (h : Tape p) (T : Table p)
    (y : Register p (width z w+1))
    (hy : prepared (Assembly.gate h T (experiment z w true)) (initial p _) y ≠ 0) :
    y.2 (Fin.last _) = true ↔
    mark (Stage.context z h T) z.1.candidate (laneLabels (initial p w).1.2.1) = true := by
  have eq : prepared (Assembly.gate h T (experiment z w true)) (initial p _) =
      prepared (Assembly.gate h T (block (ops z w))) (before z (initial p w)) := by
    rw [experiment,Placement.parsed,ite_eq_left rfl,startOps]
    exact (Fetch.chain (h:=h) (T:=T) (boot z w) (ops z w) _).trans
      (congrArg (Assembly.gate h T (block (ops z w))) (boot_ready z w h T).start)
  rw [eq] at hy
  rw [output z h T _ y hy,total_ok]

def startTime (d : ℕ) := setup p d + blockPhysical d (startOps z w)
def startBound (p : Profile) (u c w d : ℕ) := timeBound p u c d + wires p u c w
def startBits (p : Profile) (u c w : ℕ) :=
  (3*wires p u c w+6)*(wires p u c w+lengthBound p u c+1)*(23+2*portWidth p)

theorem start_price (d : ℕ) :
    startTime z w d ≤ startBound p u c w d ∧
    execSpace z w d ≤ spaceBound p u c w d ∧
    (Demand.Binary.encode (Placement.tokens (startOps z w))).length ≤ startBits p u c w := by
  obtain ⟨_,len,price,_⟩ := boot_price z w d
  refine ⟨?_,(charged z w d).2.1,?_⟩
  · have e := primitives z w d
    simp only [startTime,startBound,timeBound,startOps,blockPhysical,List.map_append,
      List.sum_append] at e price ⊢
    omega
  · rw [Demand.Binary.encoded_size,startBits]
    apply Nat.mul_le_mul_right
    refine (Placement.tokens_le _).trans (Nat.mul_le_mul ?_ (Nat.succ_le_succ ?_))
    · have e := wires_eq z w
      omega
    · rw [startOps,List.length_append]
      exact Nat.add_le_add len (lengths z w)

section
variable {P : ℕ → Profile} {U C W D : ℕ → ℕ}
    (hu : Poly U) (hc : Poly C) (hw : Poly W) (hd : Poly D)
    (hf : Poly fun i => (P i).secBytes * 8) (ha : Poly fun i => A (P i))
    (hp : Poly fun i => portWidth (P i))
    (Z : ∀ i, Packet (P i) (U i) (C i))

include hu hc hw hd hf ha hp in
theorem start_varying :
    Poly (fun i => startTime (Z i) (W i) (D i)) ∧
    Poly (fun i => execSpace (Z i) (W i) (D i)) ∧
    Poly (fun i => (Demand.Binary.encode (Placement.tokens (startOps (Z i) (W i)))).length) := by
  have two := Poly.const 2
  have one := Poly.const 1
  have four := Poly.const 4
  have six := Poly.const 6
  have eight := Poly.const 8
  have nodesP : Poly (fun i => totalSize (P i) (U i) (C i)) :=
    ((hu.mul hc).mul (((eight.mul ha).add (four.mul hf)).add (Poly.const 18))).add one
  have wireP : Poly (fun i => wires (P i) (U i) (C i) (W i)) :=
    ((hp.add hw).add ((hu.mul hf).add (nodesP.add one))).add one
  have n := (hu.mul (hf.add eight)).add ((six.mul nodesP).add one)
  have bits := (((Poly.const 3).mul wireP).add six).mul ((wireP.add n).add one)
  have serializedP := bits.mul ((Poly.const 23).add (two.mul hp))
  obtain ⟨query,seed⟩ := finite_coins hd ha
  have fixed := seed.add ((ha.pow 3).add one)
  have perUser := (hf.add ((two.mul (localRate_poly hp)).add four)).add (two.mul query)
  have time := fixed.add (((hu.mul perUser).add (six.mul nodesP)).add two)
  have space := ((fixed.add (hp.add wireP)).add (hp.add one)).add query
  exact ⟨(time.add wireP).of_le (fun i => (start_price (Z i) (W i) (D i)).1),
    space.of_le (fun i => (start_price (Z i) (W i) (D i)).2.1),
    serializedP.of_le (fun i => (start_price (Z i) (W i) (D i)).2.2)⟩

end

end
end Frodo.Security.SeedOnly.UniformGate.Shadow

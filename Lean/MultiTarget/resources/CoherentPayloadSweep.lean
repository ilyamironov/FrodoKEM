import CoherentPayloadPhysical

/-! Selector-only resource accounting. A single wire layout is reused
for every phase and tick. The two selector lists surround a separate
instruction body. The boot pass occurs once and each probe pair occurs
twice in the monitor, as in Assembly.Script.compile_cost. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}


open PrivateCoins Assembly MatrixOracle QuantumChallengeCell RewindAmplify Wire Routed
open Structural.Control StructPort.Route

namespace Sweep
variable {q : ℕ}

/-- The order of the live history and payload wires is independent of
both the phase and the tick. The last bank can have unused slots. -/
def banks {I O K : Type} {a b t : ℕ}
    (f : I ↪ Fin a) (g : O ↪ Fin b) (h : K ↪ Fin t) :
    Wiring I O K (a + (b + t)) where
  src := ⟨fun i => finSumFinEquiv (.inl (f i)),fun i j e =>
    f.injective (Sum.inl.inj (finSumFinEquiv.injective e))⟩
  dst := ⟨fun i => finSumFinEquiv (.inr (finSumFinEquiv (.inl (g i)))),fun i j e =>
    g.injective (Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective e))))⟩
  tmp := ⟨fun i => finSumFinEquiv (.inr (finSumFinEquiv (.inr (h i)))),fun i j e =>
    h.injective (Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective e))))⟩
  apart := by intro j i e; cases finSumFinEquiv.injective e
  away := by intro j i e; cases finSumFinEquiv.injective e
  far := by intro j i e; cases finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective e))

def wires (p : Profile) (w u c q n : ℕ) :=
  n * Physical.entryWidth p w + (payloadWidth p w u (4*q) + space p w u c (4*q) q)

variable [NeZero u] (d : Public p u c) (e : Physical.Entry p w) (n : ℕ)
  (ops : List (Opcode p)) (fit : ops.length ≤ q)

def board (A : Pass) (j : ℕ) : Placement d e n (4*q) A j ops (wires p w u c q n) := by
  let dev := controller d e n (4*q) A j ops
  letI := dev.finite
  letI := dev.rank
  let first := Function.Embedding.refl (HistoryPin p w n)
  let second := ((Rank.enum (Pulse.Payload.Pin p w u (4*q))).symm.trans
    (finCongr (cardPayload p w u (4*q)))).toEmbedding
  let budget : Fintype.card dev.Room ≤ space p w u c (4*q) q :=
    (controller_cost d e n (4*q) A j ops fit).2
  let last := (Rank.enum dev.Room).symm.toEmbedding.trans
    (show Fin (Fintype.card dev.Room) ↪ Fin (space p w u c (4*q) q) from
      ⟨Fin.castLE budget,fun i j h => Fin.ext (congrArg (fun x : Fin (space p w u c (4*q) q) => x.val) h)⟩)
  exact banks first second last

theorem stable (A B : Pass) (j k : ℕ) :
    (board d e n ops fit A j).src = (board d e n ops fit B k).src ∧
    (board d e n ops fit A j).dst = (board d e n ops fit B k).dst := ⟨rfl,rfl⟩

/-- This bill charges the two emitted lists independently, including
their terminal identities. -/
def price (tariff : ℕ) (A : Pass) (j : ℕ) :=
  let gs := gates d e n (4*q) A j ops (board d e n ops fit A j)
  blockPhysical tariff gs + blockPhysical tariff (daggerBlock gs)

variable (tariff : ℕ)
def passCost (A : Pass) := ∑ j : Fin (4*q), price d e n ops fit tariff A j.val

def probePairs := ∑ i : Fin (q+q),
  (passCost d e n ops fit tariff (.pre i.val) + passCost d e n ops fit tariff (.post i.val))

def listingCost := passCost d e n ops fit tariff .boot + probePairs d e n ops fit tariff

def monitorCost := passCost d e n ops fit tariff .boot + 2*probePairs d e n ops fit tariff

def passBound (p : Profile) (w u c q : ℕ) := 4*q*(2*(time p w u c (4*q) q + 1))

theorem pass_le (A : Pass) :
    passCost d e n ops fit tariff A ≤ passBound p w u c q := by
  unfold passCost passBound
  have pt (j : Fin (4*q)) : price d e n ops fit tariff A j.val ≤ 2*(time p w u c (4*q) q+1) :=
    both_cost d e n (4*q) A j.val ops (board d e n ops fit A j.val) fit tariff
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pt j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem pairs_le :
    probePairs d e n ops fit tariff ≤ 4*q*passBound p w u c q := by
  unfold probePairs
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin (q+q)) _ => Nat.add_le_add
    (pass_le d e n ops fit tariff (.pre i.val)) (pass_le d e n ops fit tariff (.post i.val)))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem listing_le :
    listingCost d e n ops fit tariff ≤ (1+4*q)*passBound p w u c q := by
  rw [listingCost,Nat.add_mul,one_mul]
  exact Nat.add_le_add (pass_le ..) (pairs_le ..)

theorem monitor_le :
    monitorCost d e n ops fit tariff ≤ (1+8*q)*passBound p w u c q := by
  rw [monitorCost,Nat.add_mul,one_mul]
  apply Nat.add_le_add (pass_le ..)
  exact (Nat.mul_le_mul_left 2 (pairs_le ..)).trans (le_of_eq (by ring))


theorem amplified_le (j : ℕ) :
    (2*j+1)*monitorCost d e n ops fit tariff ≤
    (2*j+1)*((1+8*q)*passBound p w u c q) :=
  Nat.mul_le_mul_left _ (monitor_le ..)

theorem varying {P : ℕ → Profile} {W U C Q N J : ℕ → ℕ} [∀ i, NeZero (U i)]
    (data : ∀ i, Public (P i) (U i) (C i)) (blank : ∀ i, Physical.Entry (P i) (W i))
    (program : ∀ i, List (Opcode (P i))) (ok : ∀ i, (program i).length ≤ Q i) (rates : ℕ → ℕ)
    (hw : Poly W) (hu : Poly U) (hc : Poly C) (hq : Poly Q) (hN : Poly N) (hj : Poly J)
    (hn : Poly fun i => (P i).n) (hd : Poly fun i => (P i).d)
    (hs : Poly fun i => 8*(P i).seedSEBytes)
    (hf : Poly fun i => 8*(P i).secBytes) (hz : Poly fun i => 8*(P i).saltBytes) :
    Poly (fun i => listingCost (data i) (blank i) (N i) (program i) (ok i) (rates i)) ∧
    Poly (fun i => monitorCost (data i) (blank i) (N i) (program i) (ok i) (rates i)) ∧
    Poly (fun i => (2*J i+1)*monitorCost (data i) (blank i) (N i) (program i) (ok i) (rates i)) ∧
    Poly (fun i => wires (P i) (W i) (U i) (C i) (Q i) (N i)) := by
  obtain ⟨ht,hz'⟩ := full_sweep_poly hw hu hc hq hn hd hs hf hz
  obtain ⟨hp,hl,hr,ha⟩ := profile_lengths hn hd hs hf hz
  have four := (Poly.const 4).mul hq
  have hy := (lengths_poly hw hu hc four hq hp hs hf hl hr ha).1
  have one := Poly.const 1
  have two := Poly.const 2
  have hE : Poly (fun i => Physical.entryWidth (P i) (W i)) := by
    simp only [Physical.entryWidth,Pulse.Payload.frame_bits]
    exact one.add ((one.add (((hp.add hs).add (hw.add one)).add (one.add ha))).add hf)
  have pass := four.mul (two.mul (ht.add one))
  have total : Poly (fun i => monitorCost (data i) (blank i) (N i) (program i) (ok i) (rates i)) :=
    ((one.add ((Poly.const 8).mul hq)).mul pass).of_le fun i => monitor_le _ _ _ _ (ok i) _
  exact ⟨((one.add four).mul pass).of_le (fun i => listing_le _ _ _ _ (ok i) _),
    total,((two.mul hj).add one).mul total,(hN.mul hE).add (hy.add hz')⟩

theorem monitor640 (g : KEM.Generator) (data : Public (Shadow.standard .l640 g) u c)
    (blank : Physical.Entry (Shadow.standard .l640 g) w) (n : ℕ)
    (program : List (Opcode (Shadow.standard .l640 g))) (ok : program.length ≤ q) (rate : ℕ) :
    let z := bill640 w u c q
    let y := payload640 w u q
    monitorCost data blank n program ok rate ≤
      (1+8*q)*(4*q*(2*(156*(q+1)*z + 234*y + 1))) ∧
    wires (Shadow.standard .l640 g) w u c q n =
      n*(408519+w) + (y + ((q+1)*(3*z+2+cells640 w u c q) + 9*y + 2)) := by
  intro z y
  obtain ⟨_,ht,hs⟩ := bound640 g w u c q
  have he : Physical.entryWidth (Shadow.standard .l640 g) w = 408519+w := by
    have hp : portWidth (Shadow.standard .l640 g) = 407619 :=
      congrArg (fun v => v.2.2.1) (Shadow.frodo640 g)
    unfold Physical.entryWidth
    rw [Pulse.Payload.frame_bits,hp,
      show (Shadow.standard .l640 g).seedSEBytes = 32 by rfl,
      show addressWidth (Shadow.standard .l640 g) = 512 by rfl,
      show (Shadow.standard .l640 g).secBytes = 16 by rfl]
    omega
  have m := monitor_le data blank n program ok rate
  rw [passBound,ht] at m
  refine ⟨m,?_⟩
  simp only [wires,he,hs,(dimensions640 g w u c q).1,z,y]

end Sweep

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick

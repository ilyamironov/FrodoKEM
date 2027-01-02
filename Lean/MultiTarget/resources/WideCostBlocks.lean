import WideCost
import WideFamily
import DirectPrinterPhysical

/-! Prices for the complete adaptive tape. The comparison theorem
keeps the original primitive charges visible. In particular it does
not reduce the size or the lookup cost of the compatibility bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}
open Routed (Pieces Ops sweep segment listing)

private theorem sweep_emit (f : ℕ → Ops p w) (d : ℕ) :
    sweep (fun i => emit (f i)) d = emit (sweep f d) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [sweep,sweep,ih (fun i => f (i+1))]
    exact List.flatMap_append.symm

private theorem boot_price (b : Pieces p w) (d t q : ℕ) :
    blockPhysical q (listing (pieces b) d t).boot ≤
      portWidth p + 4 * blockPhysical q (listing b d t).boot := by
  simp only [listing,pieces,sweep_emit]
  have h := start_price b.start q
  have m := emit_price (sweep (b.step .boot) d) q
  simp only [blockPhysical,List.map_append,List.sum_append] at *
  omega

private theorem probe_price (b : Pieces p w) (d i q : ℕ) :
    (segment (pieces b) d i).physical q ≤ 4 * (segment b d i).physical q := by
  simp only [Segment.physical,Routed.segment,pieces,sweep_emit]
  have h := emit_price (sweep (b.step (.pre i)) d) q
  have r := emit_price (b.read (some i)) q
  have g := emit_price (sweep (b.step (.post i)) d) q
  omega

private theorem probe_prices (b : Pieces p w) (d t q : ℕ) :
    ((listing (pieces b) d t).probes.map (Segment.physical q)).sum ≤
      4 * ((listing b d t).probes.map (Segment.physical q)).sum := by
  have h (xs : List (Fin t)) :
      (xs.map (fun i => (segment (pieces b) d i.val).physical q)).sum ≤
      4 * (xs.map (fun i => (segment b d i.val).physical q)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (probe_price b d i q) ih
  simpa only [listing,List.map_ofFn,Function.comp_def,id_eq] using h (List.ofFn id)

theorem pass_price (b : Pieces p w) (d t q : ℕ) :
    (listing (pieces b) d t).passGates q ≤ portWidth p + 4 * (listing b d t).passGates q := by
  have h := boot_price b d t q
  have g := probe_prices b d t q
  have r : blockPhysical q (listing (pieces b) d t).tail ≤
      4 * blockPhysical q (listing b d t).tail := emit_price _ _
  have l : (listing (pieces b) d t).probes.length = (listing b d t).probes.length := by
    simp only [listing,List.length_ofFn]
  unfold Assembler.Listing.passGates
  rw [l]
  omega

/-- Same seed capacity and same Grover iteration count. Every comparison
and swap has already paid for its port-level implementation. -/
theorem tape_price (b : Pieces p w) (d t q j : ℕ) :
    physical (span p (w+1)) t q j (Routed.emit (pieces b) d t) ≤
      4 * physical w t q j (Routed.emit b d t) +
        ((2*j+1)*portWidth p + j*(6*(portWidth p+(span p (w+1)+1))+12)) := by
  rw [Routed.emit,Routed.emit,Assembler.physical_emit,Assembler.physical_emit]
  have r := reflection_bound (binary p (span p (w+1)+1) (initial p _))
  have h := Nat.mul_le_mul_left (2*j+1) (pass_price b d t q)
  have f := Nat.mul_le_mul_left j (Nat.add_le_add_left r 6)
  rw [Nat.mul_add,mul_left_comm (2*j+1) 4] at h
  rw [show 6+(6*(portWidth p+(span p (w+1)+1))+6) =
      6*(portWidth p+(span p (w+1)+1))+12 by omega] at f
  rw [Nat.mul_add 4]
  omega

def roomFor (p : Profile) (r : ℕ) := portWidth p + expansion p * r

theorem sized {b : Pieces p w} {t r : ℕ} (h : Routed.Sized b d t r) :
    Routed.Sized (pieces b) d t (roomFor p r) := by
  have bound (xs : Ops p w) (le : xs.length ≤ r) :
      (emit xs).length ≤ roomFor p r :=
    (emit_length xs).trans ((Nat.mul_le_mul_left _ le).trans (Nat.le_add_left _ _))
  refine ⟨(start_length _).trans (Nat.add_le_add_left ?_ _),
    fun a i hi => bound _ (h.step a i hi), fun i => bound _ (h.read i)⟩
  exact h.start.trans (Nat.le_mul_of_pos_left _ (by unfold expansion;omega))

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

def blockLimit (a : Source.Family p U W) (C : ℕ → ℕ) (i : ℕ) :=
  roomFor p ((full p).blockSize a C i)

def tokenLimit (i : ℕ) :=
  Routed.tokens (width a sz i) (Routed.depth a i) (probes a i) (blockLimit a C i)

theorem blocks_sized (i : ℕ) (z : Packet p (U i) (C i)) :
    Routed.Sized (blocks a sz i z) (Routed.depth a i) (probes a i) (blockLimit a C i) :=
  sized (Stage.sized a C _ _ ((full p).fits a sz) _ ((full p).bounded a sz) i z)

theorem blocks_bits (i : ℕ) (z : Packet p (U i) (C i)) :
    (Demand.Binary.encode (Routed.words a (blocks a sz) i z)).length ≤
      tokenLimit a sz i * (23+2*portWidth p) := by
  rw [Demand.Binary.encoded_size]
  exact Nat.mul_le_mul_right _ (Routed.emit_size _ (blocks_sized a sz i z))

theorem blocks_price (i q j : ℕ) (z : Packet p (U i) (C i)) :
    physical (width a sz i) (probes a i) q j (Routed.words a (blocks a sz) i z) ≤
      4 * physical ((full p).wires a sz i) (probes a i) q j ((full p).tape a sz i z) +
      ((2*j+1)*portWidth p + j*(6*(portWidth p+(width a sz i+1))+12)) :=
  tape_price ((full p).blocks a sz i z) (Routed.depth a i) (probes a i) q j

variable (l : ℕ → ℕ)
def calls (i : ℕ) :=
  Routed.calls (width a sz i) (Routed.depth a i) (probes a i) (blockLimit a C i) (l i)

/-- Setup, public packet storage, registered rows, parsing, coins, and
primitive work. Output generation is a separate charge. -/
def elapsed (i : ℕ) :=
  setupTime sz a i + Stage.packetBudget p U C i + U i*p.n*rowPrice p +
    Routed.elapsed p (width a sz i) (Routed.depth a i) (probes a i) (blockLimit a C i) (l i)
def space (i : ℕ) :=
  setupSpace sz a i + Stage.packetBudget p U C i +
    Routed.space p (width a sz i) (Routed.depth a i) (probes a i) (blockLimit a C i) (l i)

theorem blocks_priced (i : ℕ) (A : Oracle p) (v : PublicData p (U i) (C i))
    (j : Fin (2^l i)) (seed : Coins p (calls a sz l i)) :
    let w := width a sz i
    let t := probes a i
    let r := blockLimit a C i
    let xs := Routed.words a (blocks a sz) i (v,MatrixOracle.registered A v.keys)
    (setupTime sz a i + Stage.packetBudget p U C i + (Port.fill A v.keys).gates +
      (Routed.bootCost p w (Routed.depth a i) t r (l i) + rate p t w +
        physical w t (calls a sz l i) j.val xs) ≤ elapsed a sz l i) ∧
    (setupSpace sz a i + Stage.packetBudget p U C i +
      Routed.memory p w (Routed.depth a i) t r (l i) ≤ space a sz l i) := by
  intro w t r xs
  obtain ⟨b,s⟩ := Routed.run_bound _ (blocks_sized a sz i (v,MatrixOracle.registered A v.keys)) j seed
  rw [(Port.fill_cost A v.keys).1]
  exact ⟨Nat.add_le_add_left b _,Nat.add_le_add_left s _⟩

include sz in
theorem blockLimit_poly : Poly (blockLimit a C) :=
  (Poly.const _).add ((Poly.const _).mul
    (Stage.block_poly a C _ sz.polynomial.1 sz.polynomial.2 (ticks_poly a sz (full p).gates)))

theorem blocks_poly (hl : Poly fun i => 2^l i) :
    Poly (fun i => tokenLimit a sz i * (23+2*portWidth p)) ∧
    Poly (elapsed a sz l) ∧ Poly (space a sz l) := by
  obtain ⟨u,c⟩ := sz.polynomial
  have b := blockLimit_poly a sz
  have h := Routed.tokens_poly (wire_poly a sz) (Routed.depth_poly a) (probes_poly a) b
  obtain ⟨ht,hs⟩ := Routed.polynomial p (wire_poly a sz) (Routed.depth_poly a)
    (probes_poly a) b hl
  have z := Poly.const 0
  have gen := (sz.users.polynomial.add sz.caps.polynomial).add a.boundGen.polynomial
  have mem := ((sz.users.space_poly z).add (sz.caps.space_poly z)).add (a.boundGen.space_poly z)
  have bank := Stage.packet_poly p U C u c
  exact ⟨h.mul (Poly.const _),
    ((((gen.add (windowTicks_poly (probes_poly a))).add bank).add
      ((u.mul (Poly.const p.n)).mul (Poly.const (rowPrice p)))).add ht),
    ((mem.add (windowSpace_poly (probes_poly a))).add bank).add hs⟩

end
end Frodo.Security.SeedOnly.UniformGate.Wide

import PublicStack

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
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! Per-address cost of printing and decoding a circuit. Charge one cell per
preloaded unary stack bit. Count machine cells at the peak over all prefixes,
including emitted bits, and reserve the entire parser representation. -/
namespace Stack
open UniformCircuit.Routine.Streaming
open SynthReader (tokens bits charge recover_bits bits_le cap cap_poly)
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {word : ∀ n, X n → List ℕ → List Bool} (m : Script input d word)
    {p : Profile} {w : ℕ}

def elapsed (i : ℕ) (r : List ℕ) (R : ℕ) (xs : List (Op p w)) (t : ℕ) :=
  (store r []).length + m.time i R + charge xs (cap p w t)

def peak (i : ℕ) (raw : List Bool) (r : List ℕ) (R : ℕ) (xs : List (Op p w)) (t : ℕ) :=
  let cells := Finset.univ.sup fun j : Fin (m.time i R + 1) =>
    ((target m).fromConfig j.val (preload m i raw r)).space
  cells + (tokens xs).length * slot p (w-1) (cap p w t)

def timeBound (p : Profile) (i R w t : ℕ) :=
  let g := cap p w t
  R + m.time i R + g * (4 * slot p (w-1) g)

def spaceBound (p : Profile) (i inputLen R w t : ℕ) :=
  let g := cap p w t
  space m i inputLen R + g * slot p (w-1) g

theorem bounded (i : ℕ) (raw : List Bool) (r : List ℕ) (R inputLen : ℕ)
    (xs : List (Op p w)) (t : ℕ) (hin : raw.length ≤ inputLen)
    (hR : (store r []).length ≤ R) (hw : 0 < w) (hx : xs.length ≤ t) :
    elapsed m i r R xs t ≤ timeBound m p i R w t ∧
    peak m i raw r R xs t ≤ spaceBound m p i inputLen R w t := by
  obtain ⟨_,ht,hs⟩ := recover_bits xs hw (bits_le xs hx)
  refine ⟨Nat.add_le_add (Nat.add_le_add_right hR _) ht,Nat.add_le_add ?_ hs⟩
  exact Finset.sup_le fun j _ => space_bound m i raw r hin hR (Nat.le_of_lt_succ j.isLt)

theorem cost_poly (p : Profile) {L R W T : ℕ → ℕ}
    (hL : Poly L) (hR : Poly R) (hw : Poly W) (ht : Poly T) :
    (Poly fun i => timeBound m p i (R i) (W i) (T i)) ∧
    (Poly fun i => spaceBound m p i (L i) (R i) (W i) (T i)) := by
  have g := cap_poly (P:=fun _ => p) hw ht (Poly.const (portWidth p))
  have w' : Poly fun i => W i - 1 := hw.of_le fun _ => Nat.sub_le _ _
  have s : Poly fun i => slot p (W i-1) (cap p (W i) (T i)) :=
    (((Poly.const _).add ((Poly.const 3).mul (w'.add (Poly.const 1)))).add
      (Poly.const 5)).add (g.add (Poly.const 1))
  obtain ⟨tm,sp⟩ := polynomial m hL hR
  exact ⟨(hR.add tm).add (g.mul ((Poly.const 4).mul s)),sp.add (g.mul s)⟩

end Stack
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

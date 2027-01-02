import FreePadBasis
import TapeWitness
import SynthColumns
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
open GHS5
variable {K : Type} [Fintype K]

/-- Transport the checked source columns along an embedding of the compact
register. The implementation may use a different workspace type. -/
theorem columns_along (base : Ietf.Primitives) (data : Wire.PublicData p U cap)
    (target : Assembly.Script p K)
    (rel : ∃ e : P → K, Function.Injective e ∧ SynthTransport.Rel h₀ T e
      (paddedScript cx ok a j cap (data, MatrixOracle.registered (ofBase p base) data.keys)
        coin k hk) target) :
    let g := (splitTape p h₀).1
    let pk := data.keys
    let task := (a.strategy j T).play pk
    let wit := cfg (u:=U) base cap (Classical.arbitrary _,T,g)
    let enc := fun x => (pke p (primitives p base T)).encrypt (pk (digestOwner p (g ∘ pk) x))
    Columns (g ∘ pk) data.fallback enc TwoMarks.pad
      (Wire.emit g (Parallel.compile task) (Hist.empty (limit:=cap)))
      ((a.strategy j T).initial pk) ((a.strategy j T).unit pk) (parallel_paired g task _)
      (parallel_bound wit task Q Q Q (a.fit j T pk)) data.salt (auxiliary coin data) data.body
      h₀ T data.candidate target := by
  intro g pk task wit enc
  obtain ⟨e,inj,rel⟩ := rel
  let pkt := (data,MatrixOracle.registered (ofBase p base) pk)
  have checked := rel.basis inj (paddedBasis cx ok a j cap pkt coin T k hk base h₀)
  unfold enc
  rw [← MatrixOracle.reencrypt_eq]
  exact ⟨_,checked⟩

/-- A public builder simulating the compact script at the private port is a
refinement. The interpolation witness is only used to instantiate the
existing source theorem. Neither the builder nor its workspace is indexed
by the witness length. -/
theorem refines_of_tape (base : Ietf.Primitives)
    (build : Wire.PublicData p U cap → Assembly.Script p K)
    (sim : ∀ (data : Wire.PublicData p U cap) (h : Tape p) (T : Table p)
      (t : ℕ) (c : Coins p t), PrivateCoins.eval c = h →
      WidePort.answer c = WidePort.specification h →
      ∃ e : P → K, Function.Injective e ∧ SynthTransport.Rel h T e
        (paddedScript cx ok a j cap (data, MatrixOracle.registered (ofBase p base) data.keys)
          c k hk) (build data)) :
    Refines build base (a.strategy j) Q Q Q (a.fit j) := by
  intro v salts aux body m
  let data : Wire.PublicData p U cap :=
    ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,salts,aux.2.2,body,m⟩
  let table := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let h := (splitTape p).symm (g,aux.1,aux.2.1)
  obtain ⟨t,c,hc,good⟩ := PrivateCoins.realizes_all h
  have hs := sim data h table t c hc good
  rw [← hc] at hs
  have done := columns_along cx ok a j cap c table k hk base data (build data) hs
  unfold auxiliary at done
  rw [hc] at done
  unfold h at done
  rw [Equiv.apply_symm_apply] at done
  exact done

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth.Read

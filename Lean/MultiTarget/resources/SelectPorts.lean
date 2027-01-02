import SelectCleanup
import MonitorOracleLimits

/-! Concrete query gates for sparse selection, placed at the same addresses
in the ideal and coefficient-specialized computations. Local permutations
are separate from the elementary address-transfer sequences. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.SelectScan
open Compact.Placement
open AddressWire.Install (Moves)
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2


local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "D" => Val (addressWidth p) → Bool
local notation "d" => placeWidth a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "board" => Port p × Bank p U × P
local notation "anc" => (fun r : board => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "E" => addressRegister a sz j z

/-- On unused bit patterns the lifted permutation is the identity. -/
def lift (e : I → K) (inj : Function.Injective e) (g : I → I) (ig : Function.Involutive g) :
    Unitary K :=
  let f := Equiv.ofInjective e inj
  let a : Equiv.Perm I := Equiv.mk g g ig ig
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (a.extendDomain f).symm

theorem lift_at (e : I → K) (inj : Function.Injective e) (g : I → I)
    (ig : Function.Involutive g) (ψ : State K) (i : I) :
    lift e inj g ig ψ (e i) = ψ (e (g i)) := by
  let f := Equiv.ofInjective e inj
  let b : Equiv.Perm I := Equiv.mk g g ig ig
  change ψ (b.extendDomain f ((f i).val)) = _
  rw [Equiv.Perm.extendDomain_apply_image]
  rfl

def packed (r : board) : reg := E (anc r)

theorem packed_inj : Function.Injective (packed a sz j z) := by
  intro x y eq
  have he := Wired.injective a sz j z eq
  exact congrArg (fun t : Z => (t.2.2.1,t.2.1.1,t.2.2.2)) he

local notation "e" => packed a sz j z
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))

structure Ports (mode : AddressWire.Mode p (placeWidth a sz j)) : Prop where
  direct : Along E (Assembly.gate h T (directLeaf a j (caps:=caps)))
    (Assembly.gate h T (mode (directFragment a sz j z).code))
  shared : Along E (Assembly.gate h T (scanLeaf a j (caps:=caps)))
    (Assembly.gate h T (mode (scanFragment a sz j z).code))

theorem ideal_ports : Ports a sz j z h T AddressWire.run :=
  ⟨(directFragment a sz j z).logical h T, (scanFragment a sz j z).logical h T⟩

theorem seeded_ports {t : ℕ} (coin : Coins p t) :
    Ports a sz j z (PrivateCoins.eval coin) T (AddressWire.seeded coin) :=
  ⟨(directFragment a sz j z).physical coin T,(scanFragment a sz j z).physical coin T⟩

variable (hp : Ports a sz j z h T mode)
include hp in
theorem private_row (addr : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8))
    (bank : Bank p U) (x : P) (ψ : State reg) :
    Assembly.gate h T (mode (directFragment a sz j z).code) ψ (e ((addr,b),bank,x)) =
      ψ (e ((addr,QROM.wordXor b (privateCode p (h addr))),bank,x)) := by
  have eq := hp.direct (WithLp.toLp 2 fun i => ψ (E i)) ψ (fun _ => rfl) (anc ((addr,b),bank,x))
  refine eq.trans ?_
  unfold directLeaf
  rw [Assembly.gate, Program.reserve_run, Program.reserve_run]
  exact Program.xor_apply (Plan.direct p P) (privateCode p) h
    (WithLp.toLp 2 (fun r => ψ (E (initial p N,(bank,clear p,clear p),r)))) addr b x

include hp in
theorem shared_row (bank : Bank p U) :
    Along (fun x : P => e (clear p,bank,x))
      ((SynthScan.ask p M (addressWidth p) Y).run T)
      (Assembly.gate h T (mode (scanFragment a sz j z).code)) := by
  let s := publicPart (Aux p U) (SynthScan.ask p M (addressWidth p) Y)
  exact Free.chain (Free.chain
    (publicPart_ok _ (bank,clear p,clear p) h T)
    (extra_ok s (initial p N) h T)) hp.shared

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free

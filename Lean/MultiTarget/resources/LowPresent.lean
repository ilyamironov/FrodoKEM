import LowLayout
import PresentCorrect
import PresentPrint

/-! Masked key presentation using the first selector bits as a clean
zero-test ladder. The bit immediately after the ladder controls translation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.ShowKey
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "board" => Port p × Bank p U × P
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => Figure5LimitedEncoding.bits p
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth
local notation "next₀" => SelectScan.present a j z i

open Mark.Route
open Route.Present (delta weight exchange exchange_elementary exchange_length weight_le exchange_moves)
open Figure5LimitedEncoding (bits)
local notation "X" => PublicGen.ofFamily a sz

include a sz in
theorem room : B+1 < N := by
  have h := Low.fits p W U (caps j) Q
  have hb := Route.Present.room p U
  unfold Low.work at h
  omega

def addr (k : Fin B) : Fin (D+1) := Route.Present.pin a sz j k

def tmp (r : Fin (B+1)) : Fin (D+1) :=
  Low.scratch a sz j (Fin.castLE (room a sz j).le r)

def enable : Fin (D+1) := Low.scratch a sz j ⟨B+1,room a sz j⟩

private theorem apart (r : Fin N) (k : Fin B) :
    Low.scratch a sz j r ≠ addr a sz j k := by
  intro e
  have eq : portWidth p + r.val = (OracleKernel.directSrc a sz j k).val := congrArg Fin.val e
  rw [OracleKernel.direct_src] at eq
  change portWidth p + r.val = portWidth p + N + OracleKernel.auxBits.eval X j + k.val at eq
  omega

theorem good : Route.Present.Good (addr a sz j) (tmp a sz j) (enable a sz j) := by
  refine ⟨?_,fun k _ => apart a sz j _ k,fun k => apart a sz j _ k,?_⟩
  · intro r s e
    exact Fin.ext (congrArg (@Fin.val N) (Low.scratch_injective a sz j e))
  · intro r e
    have h : B+1 = r.val := congrArg Fin.val (Low.scratch_injective a sz j e)
    exact (ne_of_lt r.isLt) h.symm

omit hu hc in
theorem addr_inj : Function.Injective (addr a sz j) := Route.Present.pin_inj a sz j

theorem clean (x : board) (r : Fin (B+1)) :
    (E x).2.2 (tmp a sz j r) = false := Low.scratch_read a sz j z x _

theorem disabled (x : board) :
    (E x).2.2 (enable a sz j) = false := Low.scratch_read a sz j z x _

theorem read_addr (x : board) (k : Fin B) :
    (E x).2.2 (addr a sz j k) =
      (privateAddr p x.1.1 k ^^ privateAddr p (clear p).1 k) :=
  Route.Present.pin_read a sz j z x k

theorem untouched (x : board) (r : Fin (D+1)) (far : ∀ k, r ≠ addr a sz j k) :
    (E (next₀ x)).2.2 r = (E x).2.2 r :=
  Route.Present.outside a sz j z i x r far

/-- The masked encoding transports the semantic address swap to a swap
    of zero and the packet-derived delta, including coincident endpoints. -/
theorem swap_addr (x : board) :
    (fun k => (E (SelectScan.present a j z i x)).2.2 (addr a sz j k)) =
      Equiv.swap (fun _ => false : Bits (bits p)) (delta z i)
        (fun k => (E x).2.2 (addr a sz j k)) := by
  let f : Figure5QuantumCPA.Addr p → Bits (bits p) :=
    fun v k => privateAddr p v k ^^ privateAddr p (clear p).1 k
  have inj : Function.Injective f := by
    intro v w e
    apply (privateAddr p).injective
    funext k
    have h := congrArg (fun b => b ^^ privateAddr p (clear p).1 k) (congrFun e k)
    simpa only [f,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using h
  have zero : f (clear p).1 = fun _ => false := by
    funext k
    exact Bool.xor_self _
  have h := inj.map_swap (clear p).1 (.inl (z.1.keys i)) x.1.1
  rw [zero] at h
  simp only [read_addr]
  exact h
def code := exchange p (addr a sz j) (tmp a sz j) (enable a sz j) (delta z i)

abbrev gates := Route.Present.gates

theorem elementary : ∀ g ∈ code a sz j z i, MarkGate.Elementary g :=
  exchange_elementary p _ _ _ _ (good a sz j)

theorem length : (code a sz j z i).length = 24*B+12+3*weight (delta z i) :=
  exchange_length _ _ _ _ _

theorem bound : (code a sz j z i).length ≤ gates p := by
  rw [length,gates,Route.Present.gates]
  have := weight_le (delta z i)
  omega

theorem no_queries {t : ℕ} (c : Coins p t) :
    (AddressWire.run (code a sz j z i)).calls = 0 ∧
    (AddressWire.compile c (code a sz j z i)).queries = 0 :=
  elementary_queries _ (elementary a sz j z i) c

local notation "xs" => code a sz j z i

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)

theorem logical (x : board) : Moves V₀ (E x) (E (next₀ x)) :=
  exchange_moves (good a sz j) (addr_inj a sz j) h T _ (clean a sz j z x)
    (delta z i) _ (disabled a sz j z x) rfl rfl (swap_addr a sz j z i x)
    (untouched a sz j z i x)

theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j z i)]
  exact logical a sz j z i _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have log := logical a sz j z i h T (next₀ x)
  have phy := seeded a sz j z i T coin (next₀ x)
  rw [SelectScan.present_inv a j z i x] at log phy
  exact ⟨log,phy⟩

theorem column (x : board) :
    prepared V₀ (E x) = Loader.vector (E (next₀ x)) ∧
    prepared V₁ (E x) = Loader.vector (E (next₀ x)) :=
  ⟨(logical a sz j z i h T x).column,(seeded a sz j z i T coin x).column⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.ShowKey

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.ShowKey
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open UniformCircuit.Routine.Streaming
open Routed.Joint.Switch.Focus (index0 index0_val safe)
open AddressWire.Binary (encode_append)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)] {d : ℕ}
local notation "In" => packetInput p users caps true
open Mark.Route
open Route.Present (delta deltaReader zeroPrint maskPrint exchange flank)
local notation "W" => placeWidth a sz
local notation "B" => Figure5LimitedEncoding.bits p
attribute [local irreducible] placeWidth

def script {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (users j)}
    (idx : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (code a sz j z (i j z r))) :=
  let address := fun k : Fin B =>
    OracleKernel.pin a sz d OracleKernel.privateStart k.val
      (f:=fun j => (OracleKernel.directSrc a sz j k).val)
      (fun j => OracleKernel.direct_src a sz j k)
  let out := Counter.const (input:=In) (d:=d) (portWidth p + (B+1))
  let zero := zeroPrint (p:=p) (w:=W) (m:=B) (addr:=addr a sz)
    (tmp:=fun j => tmp a sz j) (flag:=fun j => enable a sz j) address (fun k => Counter.const (portWidth p + k.val)) out
  let translation := fun ctrl => maskPrint (p:=p) (w:=W) (m:=B)
    (addr:=addr a sz) (flag:=fun j => enable a sz j) (δ:=fun j z r => delta z (i j z r))
    ctrl address out (deltaReader (i:=i) idx)
  let side := (zero.append (translation false)).append zero
  ((side.append (translation true)).append side).congr (by
    intro j z r _
    simp only [code,exchange,flank,encode_append])

def listing (j : ℕ) (z : Packet p (users j) (caps j)) :=
  (List.finRange (users j)).flatMap (code a sz j z)

def allScript : Script In d (fun j z _ => AddressWire.Binary.encode (listing a sz j z)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => index0 (users j) (atReg 1 r)) (safe idx sz.users)
  (Script.each (usersCount a sz)
    (g:=fun j z _ k => AddressWire.Binary.encode (code a sz j z (index0 (users j) k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.ShowKey

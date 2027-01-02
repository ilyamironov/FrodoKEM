import CollectCorrect
import CollectPrint

/-! Direct XOR from the private reply to one user row on the original board. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey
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
local notation "B" => p.secBytes*8
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth
local notation "next₀" => SelectScan.collect a j (caps:=caps) i
open Mark.Route
open Route.Collect (copy copy_elementary copy_length copy_moves)


def control (k : Fin B) : Fin (D+1) := Route.Collect.src a sz j k
def target (k : Fin B) : Fin (D+1) := Route.Collect.dst a sz j i k

def code := copy p (control a sz j) (target a sz j i)

abbrev gates := Route.Collect.gates

omit hu hc in
theorem disjoint (k l : Fin B) : control a sz j k ≠ target a sz j i l :=
  Route.Collect.apart a sz j i k l

omit hu hc in
theorem target_inj : Function.Injective (target a sz j i) :=
  Route.Collect.dst_inj a sz j i

omit hu hc in
theorem cnot_only : ∀ g ∈ code a sz j i, ∃ s t, s ≠ t ∧
    g = AddressWire.Instr.legacy (.localGate (.cx s t)) := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨_,_,disjoint a sz j i k k,rfl⟩

omit hu hc in
theorem elementary : ∀ g ∈ code a sz j i, MarkGate.Elementary g :=
  copy_elementary p (disjoint a sz j i)

omit hu hc in
theorem length : (code a sz j i).length = gates p :=
  copy_length p _ _

omit hu hc in
theorem no_queries {t : ℕ} (c : Coins p t) :
    (AddressWire.run (code a sz j i)).calls = 0 ∧
    (AddressWire.compile c (code a sz j i)).queries = 0 :=
  elementary_queries _ (elementary a sz j i) c

omit hu hc in
theorem bound : (code a sz j i).length ≤ gates p := (length a sz j i).le

theorem control_read (x : board) (k : Fin B) : (E x).2.2 (control a sz j k) = x.1.2 k :=
  Route.Collect.src_read a sz j z x k

theorem target_read (x : board) (k : Fin B) : (E x).2.2 (target a sz j i k) = x.2.1 i k :=
  Route.Collect.dst_read a sz j z i x k

theorem target_change (x : board) (k : Fin B) :
    (E (SelectScan.collect a j (caps:=caps) i x)).2.2 (target a sz j i k) =
      ((E x).2.2 (target a sz j i k) ^^ (E x).2.2 (control a sz j k)) := by
  rw [target_read,target_read,control_read]
  simp only [SelectScan.collect,Free.toggle,ite_true]
  rfl

local notation "xs" => code a sz j i

theorem untouched (x : board) (r : Fin (D+1))
    (far : ∀ k, r ≠ target a sz j i k) :
    (E (next₀ x)).2.2 r = (E x).2.2 r :=
  Route.Collect.outside a sz j z i x r far

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "V₀" => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => Shared.Circuit.run T (AddressWire.compile coin xs)

theorem logical (x : board) : Moves V₀ (E x) (E (next₀ x)) :=
  copy_moves (target_inj a sz j i) (disjoint a sz j i) h T _ _ rfl rfl
    (untouched a sz j z i x) (target_change a sz j z i x)

theorem seeded (x : board) : Moves V₁ (E x) (E (next₀ x)) := by
  rw [elementary_seeded _ (elementary a sz j i)]
  exact logical a sz j z i _ T x

theorem restore (x : board) :
    Moves V₀ (E (next₀ x)) (E x) ∧ Moves V₁ (E (next₀ x)) (E x) := by
  have log := logical a sz j z i h T (next₀ x)
  have phy := seeded a sz j z i T coin (next₀ x)
  rw [SelectScan.collect_inv a j (caps:=caps) i x] at log phy
  exact ⟨log,phy⟩

theorem column (x : board) :
    prepared V₀ (E x) = Loader.vector (E (next₀ x)) ∧
    prepared V₁ (E x) = Loader.vector (E (next₀ x)) :=
  ⟨(logical a sz j z i h T x).column,(seeded a sz j z i T coin x).column⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey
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
local notation "W" => placeWidth a sz
local notation "B" => p.secBytes*8
attribute [local irreducible] placeWidth

def script {i : ∀ j, Packet p (users j) (caps j) → List ℕ → Fin (users j)}
    (idx : Counter In d (fun j z r => (i j z r).val)) :
    Script In d (fun j z r => AddressWire.Binary.encode (code a sz j (i j z r))) :=
  Feed.blockPrint (p:=p) (w:=W) (m:=B)
    (g:=fun j z r k => .legacy (.localGate (.cx (control a sz j k) (target a sz j (i j z r) k))))
    (fun k => Present.cxPrint (p:=p) (w:=W)
      (u:=fun j _ _ => control a sz j k) (v:=fun j z r => target a sz j (i j z r) k)
      (OracleKernel.pin a sz d (OracleKernel.privateStart + PublicGen.Expr.hash)
        k.val (f:=fun j => (OracleKernel.directDst a sz j k).val)
        (fun j => OracleKernel.direct_dst a sz j k))
      (bankNumber a sz idx k))
    (List.finRange B)

def listing (j : ℕ) :=
  (List.finRange (users j)).flatMap (code a sz j)

def allScript : Script In d (fun j _ _ => AddressWire.Binary.encode (listing a sz j)) :=
  let idx := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let one := script a sz (i:=fun j _ r => index0 (users j) (atReg 1 r)) (safe idx sz.users)
  (Script.each (usersCount a sz)
    (g:=fun j _ _ k => AddressWire.Binary.encode (code a sz j (index0 (users j) k)))
    one (by intros; rfl)).congr (by
      intro j z r _
      simp only [listing,index0_val,AddressWire.Binary.encode,List.flatMap_assoc]
      rw [List.flatMap_def,List.finRange,List.map_ofFn]
      rfl)

def printer := (allScript a sz (d:=0)).uniform

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey

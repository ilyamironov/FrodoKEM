import LowPresent
import LowCollect
import CollectCleanup

/-! Present, query, copy, then uncompute the query and presentation on
the original register. The bank may change between the two queries. -/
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
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "packed₀" => SelectScan.packed a sz j z
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

local notation "direct₀" => AddressWire.Fragment.code (directFragment a sz j z)
local notation "key₀" => (Sum.inl (Wire.PublicData.keys (Prod.fst z) i) : Figure5QuantumCPA.Addr p)
local notation "entry" => SelectScan.present a j z i

def enter := code a sz j z i ++ direct₀
def leave := direct₀ ++ code a sz j z i

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)

local notation "seed₀" => PrivateCoins.eval coin

private theorem present_clear (b : Bank p U) (x : P) : entry (clear p,b,x) = ((key₀,Prod.snd (clear p)),b,x) := by
  simp only [SelectScan.present,Equiv.swap_apply_left]

private theorem direct_moves (b : Bank p U) (x : P) (mode : AddressWire.Mode p D)
    (hp : SelectScan.Ports a sz j z h T mode) :
    Moves (Assembly.gate h T (mode direct₀)) (packed₀ ((key₀,Prod.snd (clear p)),b,x)) (packed₀ ((key₀,digest z h i),b,x)) ∧
    Moves (Assembly.gate h T (mode direct₀)) (packed₀ ((key₀,digest z h i),b,x)) (packed₀ ((key₀,Prod.snd (clear p)),b,x)) := by
  have row (v : Bits (p.secBytes*8)) (ψ : State (AddressWire.Space p (D+1))) :
      Assembly.gate h T (mode direct₀) ψ (packed₀ ((key₀,v),b,x)) =
        ψ (packed₀ ((key₀,QROM.wordXor v (digest z h i)),b,x)) :=
    SelectScan.private_row a sz j z h T mode hp key₀ v b x ψ
  have cancel : QROM.wordXor (digest z h i) (digest z h i) = (clear p).2 :=
    funext (fun _ => Bool.xor_self _)
  have get : QROM.wordXor (clear p).2 (digest z h i) = digest z h i :=
    funext (fun _ => Bool.false_xor _)
  constructor
  · intro ψ
    rw [row,cancel]
  · intro ψ
    rw [row,get]

local notation "first₀" => enter a sz j z i
local notation "last₀" => leave a sz j z i

/-- Present the public key and obtain its digest. -/
theorem enter_correct (b : Bank p U) (x : P) :
    Moves (Assembly.gate h T (AddressWire.run first₀)) (E (clear p,b,x)) (E ((key₀,digest z h i),b,x)) ∧
    Moves ((AddressWire.compile coin first₀).run T) (E (clear p,b,x)) (E ((key₀,digest z seed₀ i),b,x)) := by
  have log := logical a sz j z i h T (clear p,b,x)
  have phy := seeded a sz j z i T coin (clear p,b,x)
  rw [present_clear a j z i b x] at log phy
  have ml := direct_moves a sz j z i h T b x _ (SelectScan.ideal_ports a sz j z h T)
  have mp := direct_moves a sz j z i seed₀ T b x _ (SelectScan.seeded_ports a sz j z T coin)
  rw [enter,AddressWire.run_append,AddressWire.compile_append]
  exact ⟨log.next ml.1,phy.next mp.1⟩

/-- Uncompute the digest before taking the key off the private port. -/
theorem leave_correct (b : Bank p U) (x : P) :
    Moves (Assembly.gate h T (AddressWire.run last₀)) (E ((key₀,digest z h i),b,x)) (E (clear p,b,x)) ∧
    Moves ((AddressWire.compile coin last₀).run T) (E ((key₀,digest z seed₀ i),b,x)) (E (clear p,b,x)) := by
  have back := restore a sz j z i h T coin (clear p,b,x)
  rw [present_clear a j z i b x] at back
  have ml := direct_moves a sz j z i h T b x _ (SelectScan.ideal_ports a sz j z h T)
  have mp := direct_moves a sz j z i seed₀ T b x _ (SelectScan.seeded_ports a sz j z T coin)
  rw [leave,AddressWire.run_append,AddressWire.compile_append]
  exact ⟨ml.2.next back.1,mp.2.next back.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.ShowKey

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
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "packed₀" => SelectScan.packed a sz j z
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth

/-- Present the public key, query the private port, XOR the reply into
one row, query again and remove the key. No typed copy operation remains. -/
def fetch := ShowKey.enter a sz j z i ++ code a sz j i ++ ShowKey.leave a sz j z i

/-- One complete pass over the digest bank, in public user order. -/
def pass := (List.finRange U).flatMap (fetch a sz j z)

open Mark.Route.Collect (deposit patch_twice patch_clear)
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "seed₀" => PrivateCoins.eval coin
local notation "V₀" => fun xs => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)
local notation "bank₀" => fun b x => E (clear p,b,x)
local notation "row₀" => fetch a sz j z i
local notation "key₀" => (Sum.inl (Wire.PublicData.keys (Prod.fst z) i) : Figure5QuantumCPA.Addr p)

/-- The middle CNOTs may change the bank. The direct port still uncomputes
    against that new bank in both executions. -/
theorem fetch_correct (b : Bank p U) (x : P) :
    Moves (V₀ row₀) (bank₀ b x) (bank₀ (deposit i (digest z h i) b) x) ∧
    Moves (V₁ row₀) (bank₀ b x) (bank₀ (deposit i (digest z seed₀ i) b) x) := by
  obtain ⟨first,first'⟩ := ShowKey.enter_correct a sz j z i h T coin b x
  have mid := logical a sz j z i h T ((key₀,digest z h i),b,x)
  have mid' := seeded a sz j z i T coin ((key₀,digest z seed₀ i),b,x)
  have last := (ShowKey.leave_correct a sz j z i h T coin (deposit i (digest z h i) b) x).1
  have last' := (ShowKey.leave_correct a sz j z i h T coin (deposit i (digest z seed₀ i) b) x).2
  dsimp only [fetch]
  rw [AddressWire.run_append,AddressWire.run_append,
    AddressWire.compile_append,AddressWire.compile_append]
  exact ⟨(first.next mid).next last,(first'.next mid').next last'⟩

private theorem add_row {p : Profile} {u c : ℕ} (z : Packet p u c) (h : Tape p)
    (i : Fin u) (is : List (Fin u)) (fresh : i ∉ is) (b : Bank p u) :
    patch z h is (deposit i (digest z h i) b) = patch z h (i::is) b := by
  funext l
  by_cases e : l = i
  · subst l; simp [deposit,patch,fresh]
  · simp [deposit,patch,e]

/-- The same physical order works with any list of distinct users. -/
theorem rows_correct (is : List (Fin U)) (nd : is.Nodup) (b : Bank p U) (x : P) :
    let ops := is.flatMap (fetch a sz j z)
    Moves (V₀ ops) (bank₀ b x) (bank₀ (patch z h is b) x) ∧
    Moves (V₁ ops) (bank₀ b x) (bank₀ (patch z seed₀ is b) x) := by
  dsimp only
  induction is generalizing b with
  | nil =>
    have emp (v : Tape p) : patch z v [] b = b := by funext k; simp [patch]
    rw [emp,emp]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨first,first'⟩ := fetch_correct a sz j z k h T coin b x
    have more := (ih tail (deposit k (digest z h k) b)).1
    have more' := (ih tail (deposit k (digest z seed₀ k) b)).2
    rw [add_row _ _ _ _ fresh] at more more'
    rw [List.flatMap_cons,AddressWire.run_append,AddressWire.compile_append]
    exact ⟨first.next more,first'.next more'⟩

local notation "all₀" => pass a sz j z

theorem pass_correct (b : Bank p U) (x : P) :
    Moves (V₀ all₀) (bank₀ b x) (bank₀ (patch z h (List.finRange U) b) x) ∧
    Moves (V₁ all₀) (bank₀ b x) (bank₀ (patch z seed₀ (List.finRange U) b) x) :=
  rows_correct a sz j z h T coin _ (List.nodup_finRange U) b x


local notation "is₀" => List.finRange U
/-- Each pass is its own inverse on the whole bank when the same
    logical tape or the same seeded coefficients are used again. -/
theorem pass_restore (b : Bank p U) (x : P) :
    Moves (V₀ all₀) (bank₀ (patch z h is₀ b) x) (bank₀ b x) ∧
    Moves (V₁ all₀) (bank₀ (patch z seed₀ is₀ b) x) (bank₀ b x) := by
  have back := (pass_correct a sz j z h T coin (patch z h is₀ b) x).1
  have back' := (pass_correct a sz j z h T coin (patch z seed₀ is₀ b) x).2
  rw [patch_twice] at back back'
  exact ⟨back,back'⟩

theorem pass_clean (x : P) :
    let initial := bank₀ (Free.blank p U) x
    let logged := bank₀ (digest z h) x
    let actual := bank₀ (digest z seed₀) x
    Moves (V₀ all₀) initial logged ∧ Moves (V₀ all₀) logged initial ∧
    Moves (V₁ all₀) initial actual ∧ Moves (V₁ all₀) actual initial := by
  have fwd := pass_correct a sz j z h T coin (Free.blank p U) x
  have back := pass_restore a sz j z h T coin (Free.blank p U) x
  rw [patch_clear,patch_clear] at fwd back
  exact ⟨fwd.1,back.1,fwd.2,back.2⟩


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.CopyKey

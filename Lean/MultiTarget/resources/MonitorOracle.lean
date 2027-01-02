import AddressInstanceCompact
import AddressPrintBridge
import PublicGenMux

/-! Packet-uniform printers for both addressed kernels on the compact
register. Their pin numbers are computed from the same layout as the
verified routes. The initial-word XOR is factored out for both kernels. -/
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
set_option maxHeartbeats 820000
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
namespace Compact
open Compact.Placement
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange
namespace OracleKernel
open PublicGen
open UniformCircuit.Routine.Streaming (Counter)
open MatrixOracle.Packed (PacketBits)
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (encode encode_append)
local notation "In" => PacketBits p users caps
local notation "X" => ofFamily a sz
local notation "size" => placeWidth a sz
local notation "script" => UniformCircuit.Routine.Streaming.Script

section Resize
variable {A D V : Type} {n m k w : ℕ} {bit : A → Bool} {l : PortMap A bit n}
    {view : A ≃ QROM.Basis D V m} {enc : D → Bits w} (b : Plan l view enc) (e : n = k)

theorem resize_src (i : Fin w) : ((b.resize e).src i).val = (b.src i).val := by
  subst k
  rfl

theorem resize_dst (i : Fin m) : ((b.resize e).dst i).val = (b.dst i).val := by
  subst k
  rfl
theorem last_val (d : Fin m ↪ Fin n) (i : Fin m) :
    ((Plan.last d) i).val = (d i).val := rfl
end Resize

def selectBits := Expr.port + Expr.selector (2*Expr.q)
def hashBits := Expr.hash + Expr.field
def auxBits := Expr.u*Expr.field + (hashBits+hashBits)
def privateStart := selectBits + auxBits
def publicStart := privateStart + hashBits
def publicKey := 1 + (Expr.seed+Expr.seed)

def scanSrc (i : Fin (keyBits p)) : Fin (size j+1) :=
  Fin.castAdd 1 ((scanPlan a sz j).src i)
def scanDst : Fin (rowBits p) ↪ Fin (size j+1) :=
  Plan.last (scanPlan a sz j).dst
def directSrc (i : Fin (bits p)) : Fin (size j+1) :=
  Fin.castAdd 1 ((directPlan a sz j).src i)
def directDst : Fin (p.secBytes*8) ↪ Fin (size j+1) :=
  Plan.last (directPlan a sz j).dst

section Locations
attribute [local irreducible] AddressWire.Plan.resize

theorem scan_src (i : Fin (keyBits p)) :
    (scanSrc a sz j i).val = publicStart.eval X j + i.val := by
  rw [scanSrc,Fin.val_castAdd,scanPlan]
  dsimp only [id]
  erw [resize_src]
  change selectBits.eval X j + (auxBits.eval X j + (hashBits.eval X j + i.val)) =
    selectBits.eval X j + auxBits.eval X j + hashBits.eval X j + i.val
  simp only [Nat.add_assoc]

theorem scan_dst (i : Fin (rowBits p)) :
    (scanDst a sz j i).val = (publicStart+publicKey).eval X j + i.val := by
  rw [scanDst,last_val,scanPlan]
  dsimp only [id]
  erw [resize_dst]
  change selectBits.eval X j + (auxBits.eval X j + (hashBits.eval X j + (keyBits p+i.val))) =
    selectBits.eval X j + auxBits.eval X j + hashBits.eval X j + keyBits p + i.val
  simp only [Nat.add_assoc]

theorem direct_src (i : Fin (bits p)) :
    (directSrc a sz j i).val = privateStart.eval X j + i.val := by
  rw [directSrc,Fin.val_castAdd,directPlan]
  dsimp only [id]
  erw [resize_src]
  exact (Nat.add_assoc (selectBits.eval X j) (auxBits.eval X j) i.val).symm

theorem direct_dst (i : Fin (p.secBytes*8)) :
    (directDst a sz j i).val = (privateStart+Expr.hash).eval X j + i.val := by
  rw [directDst,last_val,directPlan]
  dsimp only [id]
  erw [resize_dst]
  change selectBits.eval X j + (auxBits.eval X j + (bits p+i.val)) =
    selectBits.eval X j + auxBits.eval X j + bits p + i.val
  simp only [Nat.add_assoc]

end Locations

def scan : Fragment (AddressWire.Bridge.embed (Plan.pad (layoutBoard a sz j))) (scanLeaf a j (caps:=caps)) :=
  Fragment.lookupT _ _ (scanSrc a sz j) (scanDst a sz j) (scanPlan a sz j).padded

def direct : Fragment (AddressWire.Bridge.embed (Plan.pad (layoutBoard a sz j))) (directLeaf a j (caps:=caps)) :=
  Fragment.lookupH _ _ (directSrc a sz j) (directDst a sz j) (directPlan a sz j).padded

def startMask :=
  AddressWire.Mask.code p (Plan.pad (layoutBoard a sz j) (run a sz j z).initial)

theorem scan_placed :
    (scanFragment a sz j z).code =
      startMask a sz j z ++ (scan a sz j).code ++ startMask a sz j z := rfl

theorem direct_placed :
    (directFragment a sz j z).code =
      startMask a sz j z ++ (direct a sz j).code ++ startMask a sz j z := rfl

variable (d : ℕ)

def pin (e : Expr) (k : ℕ) {f : ℕ → ℕ} (eq : ∀ i, f i = e.eval X i+k) :
    Counter In d (fun i _ _ => f i) := by
  letI : ∀ i, NeZero ((X).u i) := hu
  exact (Address.number X d (e + Expr.lit k)).congr (fun i _ _ _ => (eq i).symm)

def scanPrint : script In d (fun i _ _ => encode (scan a sz i).code) :=
  AddressWire.Print.lookupT (p:=p) (W:=size)
    (fun i _ _ => scanSrc a sz i)
    (fun j => pin a sz d publicStart j.val (f:=fun i => (scanSrc a sz i j).val)
      (fun i => scan_src a sz i j))
    (fun i _ _ => scanDst a sz i)
    (fun j => pin a sz d (publicStart+publicKey) j.val (f:=fun i => (scanDst a sz i j).val)
      (fun i => scan_dst a sz i j))

def directPrint : script In d (fun i _ _ => encode (direct a sz i).code) :=
  AddressWire.Print.lookupH (p:=p) (W:=size)
    (fun i _ _ => directSrc a sz i)
    (fun j => pin a sz d privateStart j.val (f:=fun i => (directSrc a sz i j).val)
      (fun i => direct_src a sz i j))
    (fun i _ _ => directDst a sz i)
    (fun j => pin a sz d (privateStart+Expr.hash) j.val (f:=fun i => (directDst a sz i j).val)
      (fun i => direct_dst a sz i j))

def placedScanPrint (mask : script In d (fun i v _ => encode (startMask a sz i v))) :
    script In d (fun i v _ => encode (scanFragment a sz i v).code) :=
  ((mask.append (scanPrint a sz d)).append mask).congr (by
    intro i v r _
    rw [scan_placed,encode_append,encode_append])

def placedDirectPrint (mask : script In d (fun i v _ => encode (startMask a sz i v))) :
    script In d (fun i v _ => encode (directFragment a sz i v).code) :=
  ((mask.append (directPrint a sz d)).append mask).congr (by
    intro i v r _
    rw [direct_placed,encode_append,encode_append])

end OracleKernel
end Compact
end
end Frodo.Security.SeedOnly.UniformGate.Free

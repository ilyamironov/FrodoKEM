import RouteLift
import RoutePrintPin
import FeedMask
import SelectPriceWire

/-! Flat printing of a private digest query on the padded register.
Installation translates the source and reply pins by the same offset.
All public, private and reply ports retain their original numbering. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 320000
set_option pp.maxSteps 250
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open AddressWire
open UniformCircuit.Routine.Streaming
variable {p : Profile}

section
variable {n w : ℕ} (f : Fin n ↪ Fin w)

theorem install_lookupH (src : Fin (Figure5LimitedEncoding.bits p) → Fin n) (dst : Fin (p.secBytes*8) ↪ Fin n) :
    Install.code f (Bridge.lookupH (p:=p) src dst) =
      Bridge.lookupH (p:=p) (f ∘ src) (dst.trans f) := by
  have swap : Install.code f (Bridge.exchange (StructPort.hashRouter p) dst) =
      Bridge.exchange (StructPort.hashRouter p) (dst.trans f) := by
    simp only [Install.code,Bridge.exchange,Bridge.sweep,List.map_flatMap]
    rfl
  have pins : Install.code f (routeH (p:=p) src) = routeH (p:=p) (f ∘ src) := by
    simp only [Install.code,routeH,transfers,List.map_map]
    rfl
  simp only [Bridge.lookupH,invokeH,Install.append,pins,swap]
  rfl

end

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps)
    [hu : ∀ j, NeZero (users j)] [hc : ∀ j, NeZero (caps j)]
    (d : ℕ)
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "In" => packetInput p users caps true
local notation "shifted" => fun j => Route.shift (dataBits p (users j)) (pool p (users j))
  (placeWidth a sz j)
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange

theorem lift_lookupH (j : ℕ) :
    Route.lift a sz j (OracleKernel.direct a sz j).code =
    Bridge.lookupH (p:=p) (shifted j ∘ OracleKernel.directSrc a sz j)
      ((OracleKernel.directDst a sz j).trans (shifted j)) :=
  install_lookupH (p:=p) (shifted j) (OracleKernel.directSrc a sz j) (OracleKernel.directDst a sz j)

def lookupPrint : UniformCircuit.Routine.Streaming.Script In d (fun j _ _ =>
    AddressWire.Binary.encode (Route.lift a sz j (OracleKernel.direct a sz j).code)) :=
  let src := fun j => shifted j ∘ OracleKernel.directSrc a sz j
  let dst := fun j => (OracleKernel.directDst a sz j).trans (shifted j)
  (AddressWire.Print.lookupH (p:=p) (W:=Route.width a sz) (input:=In) (d:=d)
    (fun j _ _ => src j)
    (fun k => (offsetCount a sz (d:=d)).add (OracleKernel.pin a sz d OracleKernel.privateStart k.val
      (f:=fun i => (OracleKernel.directSrc a sz i k).val)
      (fun i => OracleKernel.direct_src a sz i k)))
    (fun j _ _ => dst j)
    (fun k => (offsetCount a sz (d:=d)).add (OracleKernel.pin a sz d
      (OracleKernel.privateStart + PublicGen.Expr.hash) k.val
      (f:=fun i => (OracleKernel.directDst a sz i k).val)
      (fun i => OracleKernel.direct_dst a sz i k)))).congr
      (fun j _ _ _ => congrArg AddressWire.Binary.encode (lift_lookupH a sz j).symm)

open private Feed.mask_join from FeedMask
open Figure5LimitedEncoding (bits)
open QuantumLimitedBitCost
open SelectScan.Price (privateWires private_price)

variable (j : ℕ) (z : Packet p (users j) (caps j))

/-- Install the direct query, including both initialization masks, on the
    common register. The source bits and the reply bits both shift. -/
def ask := Route.lift a sz j (directFragment a sz j z).code

def askPrint {d : ℕ} : UniformCircuit.Routine.Streaming.Script In d
    (fun j z _ => AddressWire.Binary.encode (ask a sz j z)) :=
  let mask := Feed.maskPrint a sz d
  ((mask.append (lookupPrint a sz d)).append mask).congr (by
    intro j z r _
    rw [ask,OracleKernel.direct_placed]
    simp only [Feed.mask_join])

def askLength (p : Profile) := privateWires p

def askCharge (p : Profile) (fee : ℕ) :=
  6*(p.secBytes*8) + 2*bits p + (2*reversibleGates (Figure5LimitedEncoding.basis p) (2*fee)+p.secBytes*8)
    + 2*OracleKernel.Start.weight p

theorem ask_exact (fee : ℕ) :
    AddressWire.charge fee (ask a sz j z) = askCharge p fee ∧
    (ask a sz j z).length = askLength p := by
  rw [ask,lift_charge,lift_length]
  exact OracleKernel.direct_exact a sz j z fee

theorem ask_length : (ask a sz j z).length ≤ askLength p :=
  (ask_exact a sz j z 0).2.le

theorem ask_charge (fee : ℕ) : AddressWire.charge fee (ask a sz j z) ≤ askCharge p fee :=
  (ask_exact a sz j z fee).1.le

theorem askCharge_poly (p : Profile) {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun j => askCharge p (f j)) := by
  have hash := (finite_coins hf (Poly.const (bits p))).1
  have measure := hash.of_le (fun j => hash_cost p (f j))
  exact ((Poly.const (6*(p.secBytes*8) + 2*bits p)).add measure).add
    (Poly.const (2*OracleKernel.Start.weight p))

theorem ask_queries {t : ℕ} (coin : Coins p t) :
    (AddressWire.run (ask a sz j z)).calls = 1 ∧
    (AddressWire.compile coin (ask a sz j z)).queries = 0 := by
  obtain ⟨calls,queries⟩ := lift_queries a sz j (directFragment a sz j z).code coin
  rw [ask,calls,queries,Program.weighted_calls,AddressWire.queries,private_price,
    private_price,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  exact ⟨rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect

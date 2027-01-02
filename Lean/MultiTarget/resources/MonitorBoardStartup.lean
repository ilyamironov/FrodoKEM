import MonitorBoardStartFrame
import MonitorTraceMask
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
set_option maxHeartbeats 1300000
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
local notation "valid" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Detector
open AddressWire.Install (Moves)
open WideRead.Board (outcome before)
local notation "D" => WideRead.Board.width p W U cap Q S
local notation "d" => placeWidth a sz j
local notation "Reg" => Register p (WideRead.span p W Q S)
local notation "target" => AddressWire.Space p (d+1)

local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "inj" => Coherent.Synth.place_inj (p:=p) (u:=U) W Q k₀ ℓ

open Physical.Suffix

local notation "span₀" => WideRead.span p W Q S
local notation "ord" => PublicGen.Expr.eval (PublicGen.ofFamily a sz) (offsetExpr p) j
local notation "blank₀" => placed a j (caps:=caps) (initial p span₀)
local notation "init₀" => Routing.init a sz j

private theorem other_blank (p : Profile) (n l : ℕ)
    (k : Fin ((portWidth p+n)+l))
    (off : ∀ i : Fin (portWidth p), Fin.castAdd l (Fin.castAdd n i) ≠ k) :
    concat (binary p n (initial p n),fun _ : Fin l => false) k = false := by
  revert off
  refine Fin.addCases ?_ ?_ k
  · intro r
    refine Fin.addCases ?_ ?_ r
    · intro i h
      exact (h i rfl).elim
    · intro i _
      rw [low]
      exact high (portCode p (initial p n).1) (initial p n).2 i
  · intro r _
    exact high _ _ r

private theorem zero_flipped (p : Profile) (n l width base : ℕ)
    (put : Fin (portWidth p+n+l) ↪ Fin (width+1)) (r : Bits (width+1))
    (room : base + portWidth p ≤ width)
    (pos : ∀ i, (put i).val = base + i.val)
    (inside : ∀ i, r (put i) = concat (binary p n (initial p n),fun _ : Fin l => false) i)
    (outside : ∀ k, (∀ i, put i ≠ k) → r k = false) :
    PublicGen.Traces.flips width base (Routing.pattern p) r = fun _ => false := by
  have pin (i : Fin (portWidth p)) :
      PublicGen.Traces.wire width (base+i.val) =
        put (Fin.castAdd l (Fin.castAdd n i)) := by
    apply Fin.ext
    rw [PublicGen.Traces.wire_val (show base+i.val < width by omega),pos,
        Fin.val_castAdd,Fin.val_castAdd]
  funext k
  by_cases h : ∃ i : Fin (portWidth p), PublicGen.Traces.wire width (base+i.val) = k
  · obtain ⟨i,rfl⟩ := h
    rw [PublicGen.Traces.flips_inside p room,pin,inside]
    change (concat (concat (portCode p (initial p 0).1,fun _ : Fin n => false),
      fun _ : Fin l => false) (Fin.castAdd l (Fin.castAdd n i)) ^^
        portCode p (initial p 0).1 i) = false
    rw [low,low,Bool.xor_self]
  rw [PublicGen.Traces.flips_outside p _ _ (not_exists.mp h)]
  by_cases hb : ∃ i, put i = k
  · obtain ⟨i,rfl⟩ := hb
    rw [inside]
    apply other_blank p n l i
    exact fun j he => h ⟨j,(pin j).trans (congrArg put he)⟩
  exact outside k (not_exists.mp hb)

private theorem zero_before (p : Profile) (w u c q k width base : ℕ)
    (put : Fin (WideRead.Board.width p w u c q k+1) ↪ Fin (width+1)) (r : Bits (width+1))
    (room : base + portWidth p ≤ width)
    (pos : ∀ i, (put i).val = base + i.val)
    (inside : ∀ i, r (put i) = (before w u c q k (initial p (WideRead.span p w q k))).2 i)
    (outside : ∀ j, (∀ i, put i ≠ j) → r j = false) :
    PublicGen.Traces.flips width base (Routing.pattern p) r = fun _ => false :=
  zero_flipped p (WideRead.span p w q k) (WideRead.Board.reserve p w u c q+1)
    width base put r room pos inside outside

/-- In the reverse action on amplitudes, precisely the nonzero bits of
the inner header are toggled back to zero. The spare wire is included. -/
theorem reset :
    PublicGen.Traces.flips d ord (Routing.pattern p) (register a sz j z blank₀).2 =
      fun _ => false :=
  zero_before p W U cap Q S d ord (wires a sz j) (register a sz j z blank₀).2
    (Routing.fits a sz j).header (wires_val a sz j)
    (initial_on a sz j z (initial p span₀)) (initial_off a sz j z (initial p span₀))

variable (h : Tape p) (T : Table p)
local notation "joint" => Routed.Joint.programs a j cap z h T
local notation "zero₀" => (AddressWire.empty p,initial p (d+1))

private theorem start_moves (width base : ℕ) (r : Register p (width+1))
    (hdr : r.1 = (initial p 0).1)
    (clean : PublicGen.Traces.flips width base (Routing.pattern p) r.2 = fun _ => false) :
    Moves (Assembly.gate h T (AddressWire.run (PublicGen.Traces.start p width base (Routing.pattern p))))
      (AddressWire.empty p,initial p (width+1)) (AddressWire.empty p,r) := by
  intro ψ
  calc
    _ = ψ (AddressWire.empty p,r.1,PublicGen.Traces.flips width base (Routing.pattern p) r.2) :=
      PublicGen.Traces.start_at h T ψ (AddressWire.empty p) r.1 r.2 base (Routing.pattern p)
    _ = _ := by rw [hdr,clean]; rfl

theorem init_moves :
    Moves (Assembly.gate h T (AddressWire.run init₀)) zero₀ (Wired.embed a sz j z blank₀) := by
  unfold Routing.init Wired.embed
  exact start_moves h T d ord (register a sz j z blank₀) rfl (reset a sz j z)

open Physical QuantumDecapInstrument.Sequence
local notation "E₀" => Physical.emptyEntry p W
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))

theorem startup :
    prepared (Assembly.gate h T (AddressWire.run init₀)) zero₀ =
      (layout a sz j z h T).pack (Control.blank E₀ v₀ (joint).height) := by
  rw [← Prep.bank_empty]
  refine Eq.trans ?_ (congrArg (layout a sz j z h T).pack
    (Routed.Joint.single_blank E₀ (Stage.blank p) (Source.blank p W false)
      (fun _ => none : DB (Derive p) (Seed p)) (joint).height).symm)
  erw [Assembly.Layout.single]
  rw [label]
  simp only [BitSparse.frame]
  erw [Physical.start_blank]
  exact (init_moves a sz j z h T).column

variable {t : ℕ} (coin : Coins p t)
local notation "h₀" => PrivateCoins.eval coin
local notation "jc" => Routed.Joint.programs a j cap z h₀ T

theorem seeded_startup :
    prepared ((AddressWire.compile coin init₀).run T) zero₀ =
      (layout a sz j z h₀ T).pack (Control.blank E₀ v₀ (jc).height) := by
  rw [Routing.init,PublicGen.Traces.start_compile]
  exact startup a sz j z _ T

end Compact.Detector
end
end Frodo.Security.SeedOnly.UniformGate.Free

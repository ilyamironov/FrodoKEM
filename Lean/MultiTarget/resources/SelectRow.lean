import SelectPorts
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
local notation "e₀" => packed a sz j z
local notation "op₀" => lift e₀ (packed_inj a sz j z)
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))
variable (hp : Ports a sz j z h T mode)

open Coherent.Synth (operand bankRows)
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "rs" => bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs

def localOp (g : Bank p U → P → P) (ig : ∀ b, Function.Involutive (g b)) : Program p reg :=
  .block (.fixed (op₀ (fun r => (r.1,r.2.1,g r.2.1 r.2.2)) (by
    intro r; exact Prod.ext rfl (Prod.ext rfl (ig _ _)))))

theorem localOp_along (g : Bank p U → P → P) (ig : ∀ b, Function.Involutive (g b)) (b : Bank p U) :
    Along (fun x : P => e₀ (clear p,b,x)) (SynthScan.invert (g b) (ig b))
      (Assembly.gate h T (localOp a sz j z g ig)) := by
  intro s t eq x
  refine Eq.trans ?_ (eq (g b x))
  exact lift_at e₀ (packed_inj a sz j z) (fun r => (r.1,r.2.1,g r.2.1 r.2.2))
    (by intro r; exact Prod.ext rfl (Prod.ext rfl (ig _ _))) t (clear p,b,x)

def flags (b : Bank p U) :=
  let arg := fun s : Y => operand (w:=W) z (dec s.1)
  SynthScan.flags z.1.keys z.2 (fun _ => Free.uncode b)
    (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2) rs

def feed (i : Fin M) : Program p reg :=
  localOp a sz j z (fun _ => SynthScan.feed (fun x => src x i)) (fun _ => SynthScan.feed_inv _)

def mark (i : Fin M) : Program p reg :=
  localOp a sz j z (fun b => SynthScan.mark i (fun x => flags a j z b x i))
    (fun _ => SynthScan.mark_inv _ _)

/-- Feed, query, toggle a hit, undo the query, erase the address.
The mode changes only the implementation of the two query fragments. -/
def row (i : Fin M) : Program p reg :=
  let load := feed a sz j z i
  let ask := mode (scanFragment a sz j z).code
  .seq load (.seq ask (.seq (mark a sz j z i) (.seq ask load)))

include hp in
theorem row_along (i : Fin M) (b : Bank p U) :
    Along (fun x : P => e₀ (clear p,b,x))
      ((SynthScan.check (a:=addressWidth p) (fun x => src x i)
         (fun x => flags a j z b x i) i).run T)
      (Assembly.gate h T (row a sz j z mode i)) := by
  have f := localOp_along a sz j z h T (fun _ => SynthScan.feed (fun x => src x i))
    (fun _ => SynthScan.feed_inv _) b
  have m := localOp_along a sz j z h T (fun b => SynthScan.mark i (fun x => flags a j z b x i))
    (fun _ => SynthScan.mark_inv _ _) b
  have t := shared_row a sz j z h T mode hp b
  exact f.then_gate (t.then_gate (m.then_gate (t.then_gate f)))

def rows : List (Fin M) → Program p reg
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | i :: is => .seq (rows is) (row a sz j z mode i)

include hp in
theorem rows_along (is : List (Fin M)) (b : Bank p U) :
    Along (fun x : P => e₀ (clear p,b,x))
      ((SynthScan.gather (a:=addressWidth p) src (flags a j z b) is).run T)
      (Assembly.gate h T (rows a sz j z mode is)) := by
  induction is with
  | nil => exact fun _ _ eq => eq
  | cons i is ih => exact ih.then_gate (row_along a sz j z h T mode hp i b)

def spread : Program p reg :=
  localOp a sz j z (fun _ => SynthScan.write (p:=p) (SynthScan.mask cx rs))
    (fun _ => SynthScan.write_inv _)

def forward : Program p reg :=
  .seq (rows a sz j z mode (List.finRange M)) (spread a sz j z)

include hp in
theorem forward_along (b : Bank p U) :
    Along (fun x : P => e₀ (clear p,b,x))
      (((SynthScan.gather (a:=addressWidth p) src (flags a j z b) (List.finRange M)).run T).trans
        (SynthScan.invert (SynthScan.write (p:=p) (SynthScan.mask cx rs)) (SynthScan.write_inv _)))
      (Assembly.gate h T (forward a sz j z mode)) :=
  (rows_along a sz j z h T mode hp _ b).then_gate
    (localOp_along a sz j z h T (fun _ => SynthScan.write (p:=p) (SynthScan.mask cx rs))
      (fun _ => SynthScan.write_inv _) b)

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free

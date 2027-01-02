import MarkPredFlags
import MarkGateVerified

/-! Two encodings of the same reversible mark on a typed scan board.
In the formula encoding the selected flag moves to the target bit. The
remaining board travels unchanged with that flag cleared, so no original
value of the bit is kept as a spectator. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

section
variable {I K : Type} [Fintype I] [Fintype K]

private theorem keep (s : I) {V : Unitary K} {x y : K} (m : Moves V x y) :
    Moves (act (fun _ : I => V)) (s,x) (s,y) :=
  fun ψ => m (WithLp.toLp 2 fun k => ψ (s,k))

private theorem realizes (e : I → K) (f : I → I) (hf : Function.Involutive f) (V : Unitary K)
    (move : ∀ x, Moves V (e x) (e (f x))) :
    Along e (SynthScan.invert f hf) V := by
  intro s t eq x
  have row := move (f x) t
  rw [hf x] at row
  exact row.trans (eq (f x))

private theorem keep_flags {m : ℕ} (i : Fin m) (b : Bits m) (v : Bool) :
    Function.update (SynthScan.flip i v b) i false = Function.update b i false := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [SynthScan.flip,QROM.wordXor,h]

private theorem recover_flag {m : ℕ} (i : Fin m) (b : Bits m) :
    Function.update (Function.update b i false) i (b i) = b := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]
end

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
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

/-- The same operation as in SelectScan.mark, on the typed input before
either register embedding. The port and digest bank are unrestricted. -/
def step (x : board) : board :=
  (x.1,x.2.1,SynthScan.mark i (fun y => SelectScan.flags a j z x.2.1 y i) x.2.2)

theorem step_inv : Function.Involutive (step a j z i) :=
  fun x => Prod.ext rfl (Prod.ext rfl (SynthScan.mark_inv _ _ x.2.2))

def semantic := SynthScan.invert (step a j z i) (step_inv a j z i)

local notation "pack" => SelectScan.packed a sz j z
local notation "sem" => semantic a j z i

theorem packed_along (h : Tape p) (T : Table p) :
    Along pack sem (Assembly.gate h T (SelectScan.mark a sz j z i)) := by
  intro s t eq x
  refine Eq.trans ?_ (eq (step a j z i x))
  exact SelectScan.lift_at pack (SelectScan.packed_inj a sz j z)
    (step a j z i) (step_inv a j z i) t x

private def setFlag (x : board) (d : Bool) : board :=
  (x.1,x.2.1,(x.2.2.1.1,Function.update x.2.2.1.2 i d),x.2.2.2)

local notation "set₀" => setFlag a j (caps:=caps) i

variable (n k : ℕ)
local notation "lane" => AddressWire.Space p (n+k+1)
variable (V : Unitary (AddressWire.Space p (n+k+1)))
    (pins : Bank p (users j) →
      Coherent.Synth.Stack p (widths j) (users j) (a.uniform.time j)
        (SynthField.need p (widths j)) (WideRead.Board.reserve p (widths j) (users j) (caps j) (a.uniform.time j)) →
      Bits (rowBits p) → Bits n)

/-- Each address and header can be chosen freely. The input wires are
materialized from the bank, stack and reply only. -/
def encode (bus : AddressWire.Bus p) (r : Header p) (x : board) : board × lane :=
  (set₀ x false,MarkGate.point k bus r
    (pins x.2.1 x.2.2.2.2 x.2.2.1.1.2) (x.2.2.1.2 i))

local notation "enc" => encode a j (caps:=caps) i n k pins

theorem encode_inj (bus : AddressWire.Bus p) (r : Header p) :
    Function.Injective (enc bus r) := by
  let recover := fun y : board × lane => set₀ y.1 (y.2.2.2 (MarkGate.target n k))
  have left : Function.LeftInverse recover (enc bus r) := by
    intro x
    simp only [recover,encode,setFlag,MarkGate.point,MarkGate.read_target,recover_flag]
  exact left.injective

def LaneOK : Prop :=
  ∀ b x ans d bus r, Moves V (MarkGate.point k bus r (pins b x ans) d)
    (MarkGate.point k bus r (pins b x ans) (d ^^ SelectScan.flags a j z b x i ans))

theorem lane_moves (good : LaneOK a j z i n k V pins)
    (bus : AddressWire.Bus p) (r : Header p) (x : board) :
    Moves (act (fun _ : board => V)) (enc bus r x) (enc bus r (step a j z i x)) := by
  have unchanged : set₀ (step a j z i x) false = set₀ x false := by
    simp only [setFlag,step,SynthScan.mark,keep_flags]
  have target : (step a j z i x).2.2.1.2 i =
      (x.2.2.1.2 i ^^ SelectScan.flags a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2) := by
    simp only [step,SynthScan.mark,SynthScan.flip,QROM.wordXor,ite_true]
  unfold encode
  rw [unchanged,target]
  exact keep _ (good x.2.1 x.2.2.2.2 x.2.2.1.1.2 (x.2.2.1.2 i) bus r)

/-- Both representations act like one and the same typed mark, on every
board state including arbitrary previous contents of every flag. -/
theorem bridge (good : LaneOK a j z i n k V pins)
    (h : Tape p) (T : Table p) (bus : AddressWire.Bus p) (r : Header p) :
    Function.Injective pack ∧ Function.Injective (enc bus r) ∧
    Along pack sem (Assembly.gate h T (SelectScan.mark a sz j z i)) ∧
    Along (enc bus r) sem (act (fun _ : board => V)) :=
  ⟨SelectScan.packed_inj a sz j z,encode_inj a j (caps:=caps) i n k pins bus r,
    packed_along a sz j z i h T,
    realizes _ _ (step_inv a j z i) _ (lane_moves a j z i n k V pins good bus r)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark

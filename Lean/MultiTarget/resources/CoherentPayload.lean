import DispatchAdaptiveBounds
import PackedEvalRun

/-! A tick is a fixed instruction tag with data wires. Positions and
indices are one-hot, so all targets can be read as individual controls.
The address, ciphertext, and the two literal headers are stored directly.
Every unused wire is zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact QuantumSparseStorage.SlotGates
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7600
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c H n : ℕ}

abbrev Pin (p : Profile) (w u H : ℕ) :=
  Fin 20 ⊕ Fin (H+1) ⊕ (Fin 3 × Fin (w+1)) ⊕ (Fin 2 × Fin (frameWidth p)) ⊕
    Fin u ⊕ Position p ⊕ Packed.AddrPin p ⊕ Fin (8*p.secBytes)

def width (frame latch key field work users records : ℕ) :=
  20 + (records+1) + 3*(work+1) + 2*frame + users + latch + (1+key) + field

theorem pin_count (p : Profile) (w u H : ℕ) :
    Fintype.card (Pin p w u H) =
      width (frameWidth p) (latchWidth p) (addressWidth p) (8*p.secBytes) w u H := by
  simp only [Pin, Packed.AddrPin, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    latchWidth,width]
  omega

theorem width_poly {frame latch key field work users records : ℕ → ℕ}
    (hf : Poly frame) (hl : Poly latch) (ha : Poly key) (hb : Poly field)
    (hw : Poly work) (hu : Poly users) (hr : Poly records) :
    Poly (fun i => width (frame i) (latch i) (key i) (field i) (work i) (users i) (records i)) := by
  have one := Poly.const 1
  have k := ((Poly.const 20).add (hr.add one)).add ((Poly.const 3).mul (hw.add one))
  exact ((((k.add ((Poly.const 2).mul hf)).add hu).add hl).add (one.add ha)).add hb

def hot (i : Fin n) : Bits n := fun j => decide (j = i)

theorem hot_inj : Function.Injective (hot (n:=n)) := by
  intro i j h
  have eq := congrFun h i
  simpa [hot] using eq

structure Parts (p : Profile) (w u : ℕ) where
  op : Fin 20
  target : Bits (w+1) := fun _ => false
  left : Bits (w+1) := fun _ => false
  right : Bits (w+1) := fun _ => false
  first : Bits (frameWidth p) := fun _ => false
  second : Bits (frameWidth p) := fun _ => false
  user : Bits u := fun _ => false
  latch : Position p → Bool := fun _ => false
  selection : Packed.AddrPin p → Bool := fun _ => false
  reply : Bits (8*p.secBytes) := fun _ => false

def localPart : Local (Frame p) (w+1) → Parts p w u
  | .x i => {op := 1, target := hot i}
  | .cx a i => {op := 2, target := hot i, left := hot a}
  | .ccx a b i => {op := 3, target := hot i, left := hot a, right := hot b}
  | .had i => {op := 4, target := hot i}
  | .t i => {op := 5, target := hot i}
  | .tdg i => {op := 6, target := hot i}
  | .read v i => {op := 7, target := hot i, first := frameCode p v}
  | .swap v z i => {op := 8, target := hot i, first := frameCode p v, second := frameCode p z}

def describe : Code p w u → Parts p w u
  | .gate l => localPart l
  | .expand => {op := 9}
  | .launch => {op := 10}
  | .digest => {op := 11}
  | .lanePre => {op := 12}
  | .lanePost => {op := 13}
  | .observe i => {op := 14, target := hot i}
  | .select j ct => {op := 15, user := hot j, latch := fill ct}
  | .requestPre => {op := 16}
  | .response j ct x => {op := 17, user := hot j, latch := fill ct, selection := Physical.optional (Physical.address p) x}
  | .saveReply => {op := 18}
  | .restore v => {op := 19, reply := bytes _ v}

def parts : Output p w u → Parts p w u
  | none => {op := 0}
  | some (v,_) => describe v

def timeBit (H : ℕ) : Output p w u → Bits (H+1)
  | none => fun _ => false
  | some (_,d) => fun j => decide (j.val = d)

def encode (H : ℕ) (x : Output p w u) : Pin p w u H → Bool
  | .inl i => hot (parts x).op i
  | .inr (.inl i) => timeBit H x i
  | .inr (.inr (.inl (i,j))) =>
      if i = 0 then (parts x).target j else if i = 1 then (parts x).left j else (parts x).right j
  | .inr (.inr (.inr (.inl (i,j)))) => if i = 0 then (parts x).first j else (parts x).second j
  | .inr (.inr (.inr (.inr (.inl i)))) => (parts x).user i
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => (parts x).latch i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => (parts x).selection i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => (parts x).reply i

def Valid (H : ℕ) (x : Output p w u) := ∀ v d, x = some (v,d) → d ≤ H

theorem run_valid [NeZero u] (V : View p u c) (w : ℕ) (ops : List (Opcode p))
    (A : Pass) (i : ℕ) (xs : List (Tag p)) :
    Valid i (run V w ops A i xs) := by
  intro v d e
  simpa using replay_position V ops (initial p w u c none xs) A i 0 v d e

theorem run_valid_at [NeZero u] (V : View p u c) (w : ℕ) (ops : List (Opcode p))
    (A : Pass) (i : ℕ) (xs : List (Tag p)) (hi : i ≤ H) :
    Valid H (run V w ops A i xs) :=
  fun v d e => (run_valid V w ops A i xs v d e).trans hi

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload

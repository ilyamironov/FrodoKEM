import ReaderLayersFrame
import ReaderLayersHardware
import ReaderControl
import PulseMount

/-! Physical placement of a stack of clean readout layers. The input
bank is noncontiguous. Header and scratch positions are computed in
the precise order of Stage.reserve, and capture emits in Stage.grab's
fixed (possibly different) order. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.LayerMount
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Hardware QuantumSparseStorage.SlotGates
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {w q n k u c : ℕ}

def spec (p : Profile) : Layers.Frame where
  slots := MatrixOracle.slots p
  spill := Source.Translate.spill p
  secret := 8*p.secBytes
  derive := Fintype.card (Derive p)
  row := 1+(addressWidth p+(1+8*p.seedSEBytes))
  entry := Physical.entryWidth p 0
  headers := Fintype.card (Header p)

theorem records_eq (p : Profile) (w q : ℕ) :
    (spec p).records w q = MatrixOracle.slots p + (Source.Translate.spill p + (w+1)) +
        1 + 8*p.secBytes + Stage.db p q := rfl

theorem port_eq (p : Profile) (w q : ℕ) :
    (spec p).port w q = (spec p).records w q + 2*q * Physical.entryWidth p w := by
  have e : (spec p).entry + w = Physical.entryWidth p w := by
    change Physical.entryWidth p 0 + w = _
    unfold Physical.entryWidth
    omega
  rw [Layers.Frame.port,e]

def src (p : Profile) (w q : ℕ) : Stage.Raw p w (2*q) → ℕ
  | .inl i => i.val
  | .inr (.inl i) => MatrixOracle.slots p + (Source.Translate.spill p + i.val)
  | .inr (.inr (.inl _)) => (spec p).flag w
  | .inr (.inr (.inr (.inl i))) => (spec p).records w q + i.val
  | .inr (.inr (.inr (.inr j))) => (spec p).port w q + Rank.position j

def dst (p : Profile) (w q k : ℕ) := MatrixOracle.slots p + innerWidth p w q k + 1

section Addresses
variable {A : Type} [Fintype A] [Rank A] (le : Fintype.card (Header p) + Fintype.card A ≤ k)

theorem wire_src (i : Stage.Raw p w (2*q)) :
    ((Stage.wire (p:=p) (A:=A) (k:=k) le w q).src i).val = src p w q i := by
  rcases i with i|i|i|i|i
  · rfl
  · rfl
  · rfl
  · change MatrixOracle.slots p + (Source.Translate.spill p + (w+1) +
        (1 + (8*p.secBytes + (Stage.db p q + i.val)))) = (spec p).records w q + i.val
    rw [records_eq]
    omega
  · change MatrixOracle.slots p + (Source.Translate.spill p + (w+1) +
        (1 + (8*p.secBytes + (Stage.db p q +
          (2*q*Physical.entryWidth p w + Rank.position i))))) = (spec p).port w q + Rank.position i
    rw [port_eq,records_eq]
    omega

theorem wire_tmp (i : A) :
    ((Stage.wire (p:=p) (A:=A) (k:=k) le w q).tmp i).val =
      (spec p).room w q + Rank.position i := by
  change MatrixOracle.slots p + (Source.Translate.spill p + (w+1) +
      (1 + (8*p.secBytes + (Stage.db p q + (2*q*Physical.entryWidth p w +
        (Fintype.card (Header p) + Rank.position i)))))) =
    (spec p).port w q + Fintype.card (Header p) + Rank.position i
  rw [port_eq,records_eq]
  omega

end Addresses

structure Body (p : Profile) (w q k : ℕ) where
  fn : Fn (Stage.Raw p w (2*q)) Unit
  machine : Device fn
  fits : Fintype.card (Header p) + machine.bits ≤ k

namespace Body

variable (a : Body p w q k)

def wiring : Wiring (Stage.Raw p w (2*q)) Unit a.machine.Room (lastWire p w q k + 1) :=
  letI := a.machine.finite
  letI := a.machine.rank
  Stage.wire (p:=p) (k:=k) a.fits w q

theorem placed : Device.Placed a.machine a.wiring (src p w q)
    (fun _ => dst p w q k) ((spec p).room w q) := by
  let _ := a.machine.finite
  let _ := a.machine.rank
  exact ⟨wire_src (A:=a.machine.Room) a.fits,fun _ => rfl,wire_tmp (A:=a.machine.Room) a.fits⟩

def ops := Stage.mounted a.machine a.wiring Stage.heads

def word := (locals a.ops).map (fields (w:=lastWire p w q k))

def realizes (xs : List (Layers.Layer (Token p))) (last : Layers.Layer (Token p)) :=
  Device.Realizes a.machine (fields (w:=lastWire p w q k)) reverseTag
    (src p w q) (fun _ => dst p w q k) 0 (dst p w q k) ((spec p).room w q) xs last

end Body

def stage [NeZero u] (z : Packet p u c) {f : Fn (Input p w u c (2*q)) Unit}
    (d : Device f) (le : Fintype.card (Header p) + (Stage.stage z (Stage.blank p) d).bits ≤ k) :
    Body p w q k := ⟨_,Stage.stage z (Stage.blank p) d,le⟩

theorem stage_ops [NeZero u] (z : Packet p u c) {f : Fn (Input p w u c (2*q)) Unit}
    (d : Device f) (le : Fintype.card (Header p) + (Stage.stage z (Stage.blank p) d).bits ≤ k) :
    (stage z d le).ops = Stage.applyDevice z d le := rfl

def headers (p : Profile) : List (ℕ × Token p) :=
  (Finset.univ.toList : List (Header p)).map
    (fun j => (Rank.position j,(.read,j,(initial p 0).1)))

theorem locals_append (xs ys : List (Op p n)) :
    locals (xs ++ ys) = locals xs ++ locals ys := by
  simp only [locals,List.filterMap_append]

theorem locals_map (xs : List (Local (Header p) n)) :
    locals (xs.map Op.localGate) = xs := by
  induction xs with
  | nil => rfl
  | cons l xs ih => exact congrArg (List.cons l) ih

theorem capture_eq (v : Header p ↪ Fin (n+1)) (start : ℕ)
    (eq : ∀ j, (v j).val = start + Rank.position j) :
    (locals (Stage.grab v)).map fields = Layers.capture (headers p) start := by
  have h : Stage.grab v = ((Finset.univ.toList : List (Header p)).map
      (fun j => Local.read j (v j))).map Op.localGate := by
    rw [List.map_map]
    rfl
  rw [h,locals_map,List.map_map,Layers.capture,headers,List.map_map]
  refine congrArg (fun f => (Finset.univ.toList : List (Header p)).map f) ?_
  funext j
  change ((v j).val,0,0,((.read,j,(initial p 0).1) : Token p)) = _
  rw [eq]
  rfl

theorem mounted_eq (a : Body p w q k)
    {xs : List (Layers.Layer (Token p))} {last : Layers.Layer (Token p)}
    (h : a.realizes xs last) :
    a.word = Layers.mounted (spec p) (headers p) reverseTag w q (dst p w q k) xs last := by
  have grab := capture_eq (Stage.heads.trans a.wiring.src) ((spec p).port w q)
    (fun j => a.placed.input (Stage.heads j))
  rw [Body.word,Body.ops,Stage.mounted,locals_append,locals_append,locals_map,
    List.map_append,List.map_append,grab,h.emit a.wiring a.placed]
  rfl

def indexed {X : ℕ → Type} {input : ∀ n, X n → Box.Bits} {d : ℕ} {W Q K : ℕ → ℕ}
    {xs : Layers.Stack (Token p) X} {last : Layers.Final (Token p) X}
    (a : ∀ n, X n → List ℕ → Body p (W n) (Q n) (K n))
    (reader : Layers.Reader input d (missing p) xs last)
    (h : ∀ n x r, r.length = d → (a n x r).realizes (xs n x r) (last n x r))
    (width : Counter input d (fun n _ _ => W n))
    (clock : Counter input d (fun n _ _ => Q n))
    (signal : Counter input d (fun n _ _ => dst p (W n) (Q n) (K n))) :
    Indexed input d (missing p) (fun n x r => (a n x r).word) :=
  (reader.mount (spec p) (headers p) reverseTag rfl width clock signal).congr
    (fun n x r e => (mounted_eq (a n x r) (h n x r e)).symm)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.LayerMount

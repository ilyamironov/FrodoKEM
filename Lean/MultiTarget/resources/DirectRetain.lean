import DirectEventTape
import DirectLine
import UniformBasis

/-! Carry the original register through a readout device. The detector
only uses its own staged inputs. Keeping the header and a copy of the
original bits in spectator wires makes the enlarged layout faithful
even when two labels give exactly the same readout inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware.Device
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly StructPort.Route
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 8800
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 7500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {I R : Type} {k n : ℕ} {f : Fn I Unit} (d : Device f)

def restrictInput (w : Wiring (I ⊕ Fin k) Unit R n) : Wiring I Unit R n where
  src := ⟨fun i => w.src (.inl i),fun _ _ h => Sum.inl.inj (w.src.injective h)⟩
  dst := w.dst
  tmp := w.tmp
  apart j i := w.apart j (.inl i)
  away i j := w.away (.inl i) j
  far := w.far

def retain (k : ℕ) : Device (fun bits : (I ⊕ Fin k → Bool) => f (bits ∘ Sum.inl)) where
  Room := d.Room
  finite := d.finite
  rank := d.rank
  gates := d.gates
  emit w H := d.emit (restrictInput w) H
  length w H := d.length (restrictInput w) H
  plain w H := d.plain (restrictInput w) H
  ok w _ _ x h s := d.ok (restrictInput w) x h s

theorem retain_gates (k : ℕ) : (d.retain k).gates = d.gates := rfl

variable [Fintype I] {p : Profile}

theorem retain_space (k : ℕ) : (d.retain k).space = d.space + k := by
  have h : (d.retain k).bits = d.bits := rfl
  rw [space,space,h,Fintype.card_sum,Fintype.card_fin]
  omega

def mounted (z : Register p k) (a : I → Bool) : Register p (d.retain k).space :=
  store (d.retain k).place.src (z.1,fun _ => false) (Sum.elim a z.2)

theorem recover (z : Register p k) (a : I → Bool) (j : Fin k) :
    (d.mounted z a).2 ((d.retain k).place.src (.inr j)) = z.2 j :=
  here (d.retain k).place.src (z.1,fun _ => false) (Sum.elim a z.2) (.inr j)

variable {X : Type} [Fintype X] {wt : X → ℕ} {B : ℕ}
    (L : Layout wt B (Register p k)) (a : X → I → Bool)

def layout : Layout wt B (Register p (d.retain k).space) where
  label x := d.mounted (L.label x) (a x)
  faithful x y hx hy eq := by
    have hh := congrArg Prod.fst eq
    refine L.faithful x y hx hy (Prod.ext hh ?_)
    funext j
    have h := congrFun (congrArg Prod.snd eq) ((d.retain k).place.src (.inr j))
    rw [recover,recover] at h
    exact h

theorem basis (h : Tape p) (T : Table p) (E : Finset X)
    (event : ∀ x, f (a x) () = true ↔ x ∈ E) :
    BasisTest (d.layout L a) E (gate h T (bootPos ((d.retain k).tape p) (d.retain k).positive))
      (probeBit p ((d.retain k).place.dst ())) := by
  intro x _ z hz
  let y := d.mounted (L.label x) (a x)
  let w := (d.retain k).place
  have clean : ∀ j, y.2 (w.tmp j) = false :=
    fun j => other w.src ((L.label x).1,fun _ => false) (Sum.elim (a x) (L.label x).2) _
      (fun i => w.away i j)
  have zero : y.2 (w.dst ()) = false :=
    other w.src ((L.label x).1,fun _ => false) (Sum.elim (a x) (L.label x).2) _
      (fun i => w.apart () i)
  have inputs : (y.2 ∘ w.src) ∘ Sum.inl = a x := by
    funext i
    exact here w.src ((L.label x).1,fun _ => false) (Sum.elim (a x) (L.label x).2) (.inl i)
  have row : ∀ s, gate h T (bootPos ((d.retain k).tape p) (d.retain k).positive) s
      (Hardware.add w.dst y (f ((y.2 ∘ w.src) ∘ Sum.inl))) = s y :=
    (d.retain k).run h T y clean
  rw [inputs] at row
  have eq := Direct.column _ y (Hardware.add w.dst y (f (a x))) row z hz
  rw [eq,probeBit_mem,Hardware.add,Hardware.here]
  change (y.2 (w.dst ()) ^^ f (a x) ()) = true ↔ x ∈ E
  rw [zero,Bool.false_xor]
  exact event x

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware.Device

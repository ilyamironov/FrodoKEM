import StructObserveHistory
import PhysLayoutCost

/-! # Sparse monitor specialization

Place one history cell before the lower physical layout and restore a
clean scratch suffix. Both the live source bit and the lower sparse table
remain untouched. Use the same offset encoding and nested sum tags as
the measured controller. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
namespace Record
open Physical.HeaderGate Rewind
variable {a n k d : ℕ}
namespace Sparse
open QuantumSparseStorage.SlotGates
variable {q H : ℕ} [LinearOrder (Derive p)]

def entry (z : Physical.Entry p w) : Physical.Entry p w ↪ Word (Physical.entryWidth p w) where
  toFun x := Physical.offset (Physical.entryCode p w z) (Physical.entryCode p w x)
  inj' _ _ h := (Physical.entryCode p w).injective (Physical.offset_eq _ _ _ h)

theorem entry_zero (z : Physical.Entry p w) : entry z z = fun _ => false :=
  Physical.offset_zero _

def width (p : Profile) (w a q H : ℕ) :=
  Translate.width p w + (Physical.extra p w a q H 0 + 1)

def wire (r : Cursors p w u) (a q H : ℕ) : Fin (width p w a q H) :=
  Fin.castAdd _ (Fin.natAdd (Translate.spill p) r.target)

def result (p : Profile) (w : ℕ) (b : Bool) : Physical.Entry p w :=
  .inl (.inl (blank p w b))

def observe (r : Cursors p w u) (v : Physical.Base p w) : Physical.Entry p w :=
  .inl (.inl (label r v.2.1))

variable (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q H : ℕ) (m₀ : Field p) (z : Physical.Entry p w)
    (r : Cursors p w u)

theorem wire_read (s : Physical.Label p w d) :
    (Physical.label cx q H 0 m₀ z s).2 (wire r a q H) =
    (Control.visible (Physical.Base p w) (Physical.Entry p w) d s).2.1.2.2.2 r.target := by
  simp [Physical.label,wire,Translate.reorder,Translate.extend,view,concat,finSumFinEquiv]

def tape (m : Scratch (Physical.entryWidth p w) (k+1)) (a q H : ℕ) :=
  code (entry z z) (entry z ∘ result p w) (wire r a q H) p m

/-- A recorded source bit is tagged twice, first by Transport.realize and
then by Branch.Tree.lower. This equality covers every lower history and
every old label of the new cell. -/
theorem along (d : ℕ) (m : Scratch (Physical.entryWidth p w) (k+1)) (b : Word (k+1))
    (free : clean m b) :
    Along (putRecord (I:=Physical.Base p w) (d:=d) (entry z)
      (Physical.label cx q H 0 m₀ z) b)
      (Control.record z (observe r) d)
      (Assembly.gate t T (parse ((Physical.entryWidth p w + width p w a q H) + k)
        (tape z r m a q H)).boot) := by
  exact record_along t T (wire r a q H) m b free (entry z)
    (Physical.label (h:=d) cx q H 0 m₀ z) (fun v => v.2.1.2.2.2 r.target)
    (wire_read cx q H m₀ z r) z (result p w)

/-- The displaced outer record remains faithful on the entire promised
sparse database subspace, not just on the clean input. -/
def layout (cap : d ≤ H) (b : Word k) :
    Assembly.Layout (fun v : Physical.Entry p w × Physical.Label p w d =>
      Physical.cost p w d v.2) q
      (Register p ((Physical.entryWidth p w + width p w a q H) + k)) where
  label := putRecord (entry z) (Physical.label cx q H 0 m₀ z) b
  faithful := by
    intro s t hs ht h
    have bits := merge_inj (merge_inj (congrArg Prod.snd h)).1
    have hfst := congrArg Prod.fst h
    refine Prod.ext ((entry z).injective bits.1) ?_
    apply (Physical.layout cx q H 0 m₀ z cap).faithful _ _ hs ht
    exact Prod.ext hfst bits.2

def size (p : Profile) (w a q H : ℕ) :=
  Physical.entryWidth p w + width p w a q H + (Physical.entryWidth p w + 2)

def bound (p : Profile) (w a q H : ℕ) :=
  (3*size p w a q H+6)*(34*Physical.entryWidth p w+33)

theorem tokens_le (a q H : ℕ) :
    (tape z r (Function.Embedding.refl _) a q H).length ≤ bound p w a q H :=
  code_bound (entry z z) (entry z ∘ result p w) (wire r a q H) p (Function.Embedding.refl _)

theorem polynomial (p : Profile) {work addr slots height : ℕ → ℕ}
    (hw : Poly work) (ha : Poly addr) (hq : Poly slots) (hh : Poly height) :
    Poly (fun n => size p (work n) (addr n) (slots n) (height n)) ∧
    Poly (fun n => 34*Physical.entryWidth p (work n)+33) ∧
    Poly (fun n => bound p (work n) (addr n) (slots n) (height n)) := by
  have one := Poly.const 1
  have tag := one.add ((one.add (((Poly.const (Source.frameWidth p)).add
    (hw.add one)).add (Poly.const (1+addressWidth p)))).add (Poly.const (8*p.secBytes)))
  have old := Physical.allocated_poly p hw ha hq hh (Poly.const 0)
  have sp := (tag.add old).add (tag.add (Poly.const 2))
  have time := ((Poly.const 34).mul tag).add (Poly.const 33)
  exact ⟨sp,time,(((Poly.const 3).mul sp).add (Poly.const 6)).mul time⟩

end Sparse
end Record
end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive

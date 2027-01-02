import ReaderLeafDispatch
import ReaderLeafLocal
import ReaderLeafPins

/-! Instantiation of the eight local gate forms. Test and swap are the
whole spill circuits, with the live target and scratch bank inserted
in the same positions used by HeaderGate.lower. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Physical Physical.HeaderGate
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (literal)
variable {p : Profile} {u c w q k d m : ℕ} {X : ℕ → Type}
    {input : ∀ n, X n → Streaming.Box.Bits} {W K : ℕ → ℕ}

def scale (f : Fin m → ℕ) : Physical.HeaderGate.Atom (Header p) m → RawGate p
  | .cx i j => (f i,f j,0,literal .cx)
  | .ccx i j k => (f i,f j,f k,literal .ccx)
  | .read h i => (f i,0,0,.read,h,(initial p 0).1)
  | .swap h t i => (f i,0,0,.swap,h,t)

def scaleReader {f : ∀ n, X n → List ℕ → Fin m → ℕ}
    (a : ∀ i, Counter input d (fun n x r => f n x r i))
    (xs : List (Physical.HeaderGate.Atom (Header p) m)) :
    Indexed input d (missing p) (fun n x r => xs.map (scale (f n x r))) := by
  let z := Counter.const (input:=input) (d:=d) 0
  induction xs with
  | nil => exact Indexed.nil
  | cons g gs ih =>
    cases g with
    | cx i j =>
      exact (Indexed.single (a i) (a j) z (Read.const (literal .cx))).append ih
    | ccx i j l =>
      exact (Indexed.single (a i) (a j) (a l) (Read.const (literal .ccx))).append ih
    | read h i =>
      exact (Indexed.single (a i) z z
        (Read.const ((.read,h,(initial p 0).1) : Token p))).append ih
    | swap h t i =>
      exact (Indexed.single (a i) z z (Read.const ((.swap,h,t) : Token p))).append ih

def bankIndex (j : Scratch (Source.Translate.spill p) k) (i : Fin (w+1))
    (v : Fin (pinsWidth (Source.Translate.spill p))) :=
  MatrixOracle.slots p + (Physical.HeaderGate.pin j i v).val

def live (p : Profile) (i : Fin (w+1)) := MatrixOracle.slots p + (Source.Translate.spill p+i.val)

def localProgram (j : Scratch (Source.Translate.spill p) k)
    (i l t : Fin (w+1)) : Form (Source.Frame p) → List (RawGate p)
  | .idle => []
  | .flip => [(live p i,0,0,literal .flip)]
  | .cx => [(live p i,live p l,0,literal .cx)]
  | .ccx => [(live p i,live p l,live p t,literal .ccx)]
  | .had => [(live p i,0,0,literal .had)]
  | .t => [(live p i,0,0,literal .t)]
  | .tdg => [(live p i,0,0,literal .tdg)]
  | .read h => (get (canonicalScratch _) (Source.Translate.divide p h) (0 : Fin 1)).map
      (scale (bankIndex j i))
  | .swap h v => (move (canonicalScratch _) (Source.Translate.divide p h)
      (Source.Translate.divide p v) (0 : Fin 1)).map (scale (bankIndex j i))

def localFields (j : Scratch (Source.Translate.spill p) k)
    (t : Parts (Source.Frame p) w) := localProgram j t.a t.b t.c t.tag

def localReaders (j : ∀ n, Scratch (Source.Translate.spill p) (K n))
    {v : ∀ n, X n → List ℕ → Parts (Source.Frame p) (W n)}
    (a : LocalReaders input d v)
    (offset : ∀ i, Counter input d (fun n _ _ =>
      MatrixOracle.slots p + (Source.Translate.width p (W n)+(j n i).val))) :
    Indexed input d (missing p) (fun n x r => localFields (j n) (v n x r)) := by
  let c := Counter.const (input:=input) (d:=d)
  let base := c (MatrixOracle.slots p)
  let spill := c (Source.Translate.spill p)
  let i := base.add (spill.add a.a)
  let l := base.add (spill.add a.b)
  let t := base.add (spill.add a.c)
  let f := fun n x r => bankIndex (j n) (v n x r).a
  have addr : ∀ b, Counter input d (fun n x r => f n x r b) := by
    intro b
    refine Fin.addCases ?_ ?_ b
    · intro b
      refine Fin.addCases ?_ ?_ b
      · intro b
        exact (c (MatrixOracle.slots p + b.val)).congr (by
          intro n x r _
          simp [f,bankIndex,Physical.HeaderGate.pin,Physical.HeaderGate.address])
      · intro b
        exact i.congr (by
          intro n x r _
          simp [f,bankIndex,Physical.HeaderGate.pin,Physical.HeaderGate.work])
    · intro b
      exact (offset b).congr (by
        intro n x r _
        simp [f,bankIndex,Physical.HeaderGate.pin,Physical.HeaderGate.slot,Source.Translate.width])
  refine Indexed.select a.tag (arms:=fun g n x r =>
    localProgram (j n) (v n x r).a (v n x r).b (v n x r).c g) ?_
  intro g
  cases g with
  | idle => exact Indexed.nil
  | flip => exact Indexed.single i (c 0) (c 0) (Read.const (literal .flip))
  | cx => exact Indexed.single i l (c 0) (Read.const (literal .cx))
  | ccx => exact Indexed.single i l t (Read.const (literal .ccx))
  | had => exact Indexed.single i (c 0) (c 0) (Read.const (literal .had))
  | t => exact Indexed.single i (c 0) (c 0) (Read.const (literal .t))
  | tdg => exact Indexed.single i (c 0) (c 0) (Read.const (literal .tdg))
  | read h => exact scaleReader (f:=f) addr _
  | swap h v => exact scaleReader (f:=f) addr _

def localArgs (g : Option (Local (Source.Frame p) (w+1))) : Parts (Source.Frame p) w :=
  parts (g.map (Local.proxyTypeEquiv _ _).symm)

def localArgsReader {g : ∀ n, X n → List ℕ → Option (Local (Source.Frame p) (W n+1))}
    (a : Radix.Digit input d (fun n => Radix.localGate p (W n+1)) g)
    (width : Counter input d (fun n _ _ => W n)) :
    LocalReaders input d (fun n x r => localArgs (g n x r)) := by
  let h : Radix (Source.Frame p) := ⟨_,(Fintype.equivFin _).symm⟩
  refine parseLocal h (v:=fun n x r => (g n x r).map (Local.proxyTypeEquiv _ _).symm)
    ⟨a.counter.congr ?_⟩ (width.add (Counter.const 1))
  intro n x r _
  cases g n x r <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf

import DirectFlow
import DirectRegion
import PhysStart
import StructControlTape

/-! Coherent feedback on a single physical register. Every measurement
uses one initially blank bit. Earlier records can be entangled with the
work register. The same list executes on every recorded branch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical
open Structural.Control (controlledH controlledH_apply chain block_eq)

def data (p : Profile) (k : ℕ) (i : Fin (w+1)) : Fin (Translate.width p w + k) :=
  Fin.castAdd k (Fin.natAdd (spill p) i)

def recBit (p : Profile) (w : ℕ) (i : Fin k) : Fin (Translate.width p w + k) :=
  Fin.natAdd (Translate.width p w) i

theorem apart (p : Profile) (i : Fin (w+1)) (j : Fin k) :
    data p k i ≠ recBit p w j := Suffix.ne _ _

def active (r : Bits k) (x : Wires p w) : Register p (Translate.width p w + k) :=
  Suffix.append r (reorder p w x)

theorem peek (r : Bits k) (x : Wires p w) (i : Fin (w+1)) :
    (active r x).2 (data p k i) = Flow.read i x :=
  (Suffix.low _ r (Fin.natAdd (spill p) i)).trans
    (Suffix.high (divide p (view p w x).1).2 (view p w x).2 i)

theorem stored (r : Bits k) (x : Wires p w) (i : Fin k) :
    (active r x).2 (recBit p w i) = r i := Suffix.high _ _ _

theorem update_bank (r : Bits k) (x : Wires p w) (i : Fin k) (b : Bool) :
    Function.update (active r x).2 (recBit p w i) b = (active (Function.update r i b) x).2 := by
  funext j
  obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=Translate.width p w) (n:=k)).surjective j
  cases l with
  | inl l =>
    change Function.update (active r x).2 (Fin.natAdd (Translate.width p w) i) b (Fin.castAdd k l) = _
    rw [Function.update_of_ne (Suffix.ne l i)]
    exact (Suffix.low _ _ _).trans (Suffix.low _ _ _).symm
  | inr l =>
    by_cases h : l = i
    · subst l
      change Function.update (active r x).2 (recBit p w i) b (recBit p w i) =
        (active (Function.update r i b) x).2 (recBit p w i)
      rw [Function.update_self,stored,Function.update_self]
    · have ne : recBit p w l ≠ recBit p w i := by
        intro e; exact h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
      change Function.update (active r x).2 (recBit p w i) b (recBit p w l) =
        (active (Function.update r i b) x).2 (recBit p w l)
      rw [Function.update_of_ne ne,stored,stored,Function.update_of_ne h]

def readGate (p : Profile) (i : Fin (w+1)) (j : Fin k) : Local (Header p) (Translate.width p w + k) :=
  .cx (data p k i) (recBit p w j)

theorem readGate_ok {f : Fin (d+1) → Fin k} (a : Region f) (i : Fin (w+1))
    (s : State (Register p (Translate.width p w + k))) (b : Bool) (h : LogBits d) (x : Wires p w) :
    (readGate p i (f 0)).run s (active ((a.after b).put h) x) =
      s (active ((a.after (b ^^ Flow.read i x)).put h) x) := by
  rw [readGate,Local.run,dite_eq_left (apart _ _ _)]
  change s (Local.toggle _ (fun v => v.2 (data p k i)) (active ((a.after b).put h) x)) = _
  rw [Local.toggle,peek]
  cases hx : Flow.read i x
  · simp
  · simp only [ite_true,Bool.xor_true]
    rw [Local.flip,stored,a.atHead,update_bank,a.write]
    rfl

def feed (p : Profile) (i : Fin (w+1)) (j : Fin k) : Feedback → List (Local (Header p) (Translate.width p w + k))
  | .had => controlledH (recBit p w j) (data p k i)
  | .flip => [.cx (recBit p w j) (data p k i)]

theorem feed_ok (i : Fin (w+1)) (j : Fin k) (b : Feedback) (t : Tape p) (T : Table p)
    (s : State (Register p (Translate.width p w + k))) (r : Bits k) (x : Wires p w) :
    chain (feed p i j b) s (active r x) =
      if r j then gate t T (Suffix.push p k (b.command i)).lower s (active r x) else s (active r x) := by
  cases b with
  | had =>
    rw [feed,controlledH_apply _ _ (apart p i j).symm,stored]
    rfl
  | flip =>
    rw [feed,chain,Local.run,dite_eq_left (apart p i j).symm]
    change s (Local.toggle _ (fun v => v.2 (recBit p w j)) (active r x)) = _
    rw [Local.toggle,stored]
    cases h : r j <;> rfl

theorem work (t : Tape p) (T : Table p) (r : Bits k) (g : Command w) :
    Along (active r) (meaning T g) (gate t T (Suffix.push p k g).lower) := by
  intro s v eq x
  let a : State (Register p (Translate.width p w)) := WithLp.toLp 2 (fun y => v (Suffix.append r y))
  exact (Suffix.step r t T g a v (fun _ => rfl) _).trans (Translate.one t T g s a eq x)

end
end Frodo.Security.SeedOnly.UniformGate.Direct

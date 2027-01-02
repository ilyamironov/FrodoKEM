import DirectRun

/-! The output bit is in the work prefix. Binary records are followed by
a disjoint region for the other logical columns and a zero probe bit. -/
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

open Physical RewindAmplify
open Structural.Control (controlledH controlledH_apply chain block_eq)

namespace Board

def fresh (d k : ℕ) : Region (Fin.castAdd k : Fin d → Fin (d+k)) where
  put h := concat (h,fun _ => false)
  point _ _ := Suffix.low _ _ _
  changeAt _ _ _ := Suffix.replace _ _ _ _

abbrev last (p : Profile) (w d k : ℕ) := Translate.width p w + (d+(1+k))

def live (p : Profile) (w d k : ℕ) : LogBits d × Wires p w ↪ Register p (last p w d k+1) where
  toFun x := active ((fresh d (1+k+1)).put x.1) x.2
  inj' := by
    intro x y h
    have z := (Suffix.append_eq _ _ _ _).mp h
    exact Prod.ext ((fresh d (1+k+1)).inject z.2) ((reorder p w).injective z.1)

def spare (p : Profile) (w d : ℕ) (bit : Bool) (x : Register p k) :
    Register p (last p w d k+1) :=
  (x.1,concat (a:=Translate.width p w) (b:=d+(1+k+1)) ((fun _ : Fin (Translate.width p w) => bit),
    concat (a:=d) (b:=1+k+1) ((fun _ : Fin d => false),concat (a:=1+k) (b:=1)
      (concat (a:=1) (b:=k) ((fun _ : Fin 1 => true),x.2),
      (fun _ : Fin 1 => false)))))

theorem spare_inj (p : Profile) (w d : ℕ) (a b : Bool) (x y : Register p k)
    (h : spare p w d a x = spare p w d b y) : x = y := by
  simp only [spare,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Prod.ext h.1 h.2.2.2.1.2

theorem separated (x : LogBits d × Wires p w) (z : Bool) (y : Register p k) :
    live p w d k x ≠ spare p w d z y := by
  intro h
  change active ((fresh d (1+k+1)).put x.1) x.2 = _ at h
  simp only [active,Suffix.append,fresh,spare,
    Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  have e := congrFun h.2.2.2 (Fin.castAdd 1 (Fin.castAdd k (0 : Fin 1)))
  rw [Suffix.low,Suffix.low] at e
  contradiction

theorem signal (x : LogBits d × Wires p w) (i : Fin (w+1)) (k : ℕ) :
    (live p w d k x).2 (data p (d+(1+k)+1) i) = Flow.read i x.2 :=
  peek _ _ _

theorem spare_signal (w d : ℕ) (z : Bool) (y : Register p k) (i : Fin (w+1)) :
    (spare p w d z y).2 (data p (d+(1+k)+1) i) = z := Suffix.low _ _ _

theorem off (x : LogBits d × Wires p w) (k : ℕ) :
    (live p w d k x).2 (Fin.last _) = false := by
  change (live p w d k x).2 (Fin.natAdd (Translate.width p w) (Fin.natAdd d (Fin.last (1+k)))) = _
  exact (stored _ x.2 (Fin.natAdd d (Fin.last (1+k)))).trans
    (Suffix.high x.1 (fun _ : Fin (1+k+1) => false) _)

theorem spare_off (w d : ℕ) (z : Bool) (y : Register p k) :
    (spare p w d z y).2 (Fin.last _) = false := by
  change (spare p w d z y).2 (Fin.natAdd (Translate.width p w)
    (Fin.natAdd d (Fin.natAdd (1+k) (0 : Fin 1)))) = _
  simp only [spare,Suffix.high]

def listing (p : Profile) (q k : ℕ) (a : Flow w) : Assembler.Listing p (last p w a.count k) where
  boot := a.emit p (a.count+(1+k)+1) (Fin.castAdd (1+k+1))
  probes := List.replicate q ⟨[],[],[],Fin.last _⟩
  tail := []
  signal := data p (a.count+(1+k)+1) a.output

def src (p : Profile) (w : ℕ) := (EuclideanSpace.single (Source.blank p w false) 1 : State (Wires p w))

theorem init (k : ℕ) : live p w d k ((fun _ => false),Source.blank p w false) = initial p _ := by
  change Suffix.append (concat ((fun _ : Fin d => false),fun _ : Fin (1+k+1) => false))
    (reorder p w (Source.blank p w false)) = _
  rw [concat_zero,blank_reorder]
  exact (Suffix.initial_eq p (Translate.width p w) (d+(1+k)+1)).symm

theorem boot (t : PrivateCoins.Tape p) (T : Table p) (q k : ℕ) (a : Flow w)
    (z : LogBits a.count × Wires p w) :
    prepared (gate t T (block (listing p q k a).boot)) (initial p _)
      (live p w a.count k z) = ((a.paths T).vector (src p w)) z := by
  rw [Suffix.prep, ← init (p:=p) (w:=w) (d:=a.count) k]
  apply Flow.run t T a (fresh a.count (1+k+1)) (src p w) _ _ z.1 z.2
  intro h x
  change EuclideanSpace.single (live p w a.count k _) (1:ℂ) (live p w a.count k (h,x)) = _
  by_cases he : h = fun _ => false <;> simp [src,(live p w a.count k).injective.eq_iff,he]

end Board
end
end Frodo.Security.SeedOnly.UniformGate.Direct

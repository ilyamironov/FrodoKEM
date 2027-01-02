import WideLayout
import WidePrintBoot
import PulseFull

/-! Prepare the work-wire image first. The public loader uses the physical
header and selected work wires and returns that header to its blank value.
No stage of the translated controller needs the old physical address. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

def set (p : Profile) (n : ℕ) :=
  (List.finRange (span p n+1)).filter (store (initial p n)).2

def setPort (p : Profile) (n : ℕ) := Shadow.flips p (set p n)

theorem set_eq (p : Profile) (n : ℕ) :
    set p n = (Shadow.Print.setBits p).map (address n (extra p)) := by
  rw [set,binary_store]
  change (List.finRange ((portWidth p+n)+extra p)).filter
    (concat (concat (portCode p (initial p 0).1,fun _ : Fin n => false),
      fun _ : Fin (extra p) => false)) = _
  rw [Shadow.Print.padded,Shadow.Print.padded,List.map_map]
  rfl

theorem prefix_price (p : Profile) (n d : ℕ) :
    (setPort p n).length ≤ portWidth p ∧ blockPhysical d (setPort p n) ≤ portWidth p+1 ∧
    (block (setPort p n)).calls = 0 := by
  have le : (set p n).length ≤ portWidth p := by
    rw [set_eq,List.length_map]
    exact Shadow.Print.count p
  obtain ⟨a,b⟩ := Shadow.flips_price p d (set p n)
  exact ⟨by simpa only [setPort,Shadow.flips,List.length_map,List.length_reverse] using le,
    a.le.trans (Nat.succ_le_succ le),b⟩

theorem prefix_words (p : Profile) (n : ℕ) :
    Assembler.ins (setPort p n) = Assembler.ins (Shadow.Print.constantBoot p) := by
  rw [setPort,set_eq,Shadow.Print.constantBoot,Shadow.flips,Shadow.flips,
    ← List.map_reverse,← List.map_reverse,List.map_map,List.map_map]
  generalize (Shadow.Print.setBits p).reverse = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,Assembler.ins,List.flatMap_cons,Assembler.ins,
      List.flatMap_cons,← Assembler.ins,← Assembler.ins,ih]
    rfl

theorem prefix_ok (h : Tape p) (T : Table p) (n : ℕ) :
    Fetch.Pull h T (setPort p n) (initial p _) (store (initial p n)) := by
  have e := Shadow.fill h T (set p n) ((List.nodup_finRange _).filter _)
  have he : Shadow.marked (set p n) = (store (initial p n)).2 := by
    funext i
    simp [Shadow.marked,set]
  rw [he] at e
  exact e

def fixPort (x : Register p n) :=
  Placement.put (pin p n) (store (initial p n)).2 x

theorem fixPort_eq (x : Register p n) (e : x.1 = (initial p n).1) :
    fixPort x = store x := by
  refine Placement.put_eq _ _ _ _ e (fun i => (read x i).symm) ?_
  intro j off
  change packed (portCode p (initial p n).1) (initial p n).2 (zeros p) j = packed (portCode p x.1) x.2 (zeros p) j
  rw [e]
  revert off
  refine Fin.addCases (m:=portWidth p+n) (n:=extra p) ?_ ?_ j
  · intro r
    refine Fin.addCases ?_ ?_ r
    · intro i _; simp only [packed,lo]
    · intro i h; exact (h i rfl).elim
  · intro i _; simp only [packed,hi]

def start (xs : List (Op p n)) : Routed.Ops p (span p n) :=
  setPort p n ++ Placement.lift (pin p n) xs

variable (h : Tape p) (T : Table p)
theorem start_ok (xs : List (Op p n)) (x : Register p n)
    (e : x.1 = (initial p n).1)
    (hx : prepared (gate h T (block xs)) (initial p n) = Loader.vector x) :
    prepared (gate h T (block (start xs))) (initial p _) = Loader.vector (store x) := by
  have inj : Function.Injective (fixPort (p:=p) (n:=n)) := Placement.put_injective _ _
  have eq := Placement.along h T (pin p n) (store (initial p n)).2 xs
  let U := gate h T (block (Placement.lift (pin p n) xs))
  have sub : ∀ y, prepared U (fixPort (initial p n)) (fixPort y) = Loader.vector x y := by
    rw [← hx]
    exact eq _ _ (fun y => by
      change Loader.vector (fixPort (initial p n)) (fixPort y) = Loader.vector (initial p n) y
      simp [Loader.vector,inj.eq_iff])
  rw [start,concat_gate]
  change U (prepared (gate h T (block (setPort p n))) (initial p _)) = _
  rw [(prefix_ok h T n).start,← fixPort_eq (initial p n) rfl,← fixPort_eq x e]
  change prepared U (fixPort (initial p n)) = Loader.vector (fixPort x)
  ext z
  by_cases hz : ∃ i, fixPort i = z
  · obtain ⟨y,rfl⟩ := hz
    rw [sub]
    simp [Loader.vector,inj.eq_iff]
  · rw [no_escape _ inj _ _ sub (by simp [Loader.vector,prepared]) z hz]
    have ne : z ≠ fixPort x := fun f => hz ⟨x,f.symm⟩
    simp [Loader.vector,ne]

end
end Frodo.Security.SeedOnly.UniformGate.Wide

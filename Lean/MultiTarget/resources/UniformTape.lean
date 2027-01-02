import BitPin
import UniformPorts
import UniformFlag

/-! A finite instruction stream for the reversible oracle interface.
Addresses of work wires are built by advancing three cursors. There are
no unitary literals, event tables or user-provided reindexings. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

inductive Op (p : Profile) (w : ℕ)
  | localGate (g : Local (Header p) w)
  | shared
  | privateHash
  | tap (j : ReplyPin p) (i : Fin w)
  | drive (src : Option (ReplyPin p)) (dst : ReplyPin p) (i : Fin w)

def Op.lower : Op p w → Program p (Register p w)
  | .localGate g => .block (.fixed g.run)
  | .shared => .block (expand p w)
  | .privateHash => hash p w
  | .tap j i => .block (.fixed (ReplyPin.atWork j i))
  | .drive s j i => .block (.fixed (ReplyPin.atPort s j i))

def block : List (Op p w) → Program p (Register p w)
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | g :: gs => .seq g.lower (block gs)

theorem block_size (gs : List (Op p w)) : (block gs).leaves = gs.length + 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have one : g.lower.leaves = 1 := by cases g <;> rfl
    change g.lower.leaves + (block gs).leaves = _
    rw [one,ih,List.length_cons]
    omega

/-- A comparison can only inspect a designated wire. -/
def probeBit (p : Profile) (i : Fin w) : Finset (Register p w) :=
  event (binary p w) (some (Fin.natAdd (portWidth p) i))

theorem probeBit_mem (i : Fin w) (x : Register p w) :
    x ∈ probeBit p i ↔ x.2 i = true := by
  rw [probeBit,mem_event]
  simp [signal,binary,pair,concat,finSumFinEquiv]

def initial (p : Profile) (w : ℕ) : Register p w :=
  (( (.inl (Vector.replicate _ 0), fun _ => false),
     (.inr (.inl (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)),
      fun _ => false)),fun _ => false)

inductive Tag
  | incA | incB | incC | reset | flip | cx | ccx | had | t | tdg | read | swap | expand | hash | boot | pre | test | post | tail | close | tap | poke | shear
  deriving DecidableEq

instance : Fintype Tag :=
  ⟨{.incA, .incB, .incC, .reset, .flip, .cx, .ccx, .had, .t, .tdg, .read, .swap, .expand, .hash, .boot, .pre, .test, .post, .tail, .close, .tap, .poke, .shear},
    by intro x; cases x <;> simp⟩

/-- The two header literals have fixed widths for the entire family.
They encode comparisons, transpositions and one-hot wire selectors. -/
abbrev Token (p : Profile) := Tag × Header p × Header p

structure Segment (p : Profile) (w : ℕ) where
  pre : List (Op p w)
  test : List (Op p w)
  post : List (Op p w)
  signal : Fin w

def Segment.size (s : Segment p w) := s.pre.length + s.test.length + s.post.length

def Segment.emit (s : Segment p w) : Assembly.Cell p (Register p w) :=
  ⟨block s.pre.reverse,block s.test.reverse,block s.post.reverse,probeBit p s.signal⟩

structure Reader (p : Profile) (w : ℕ) where
  i : Fin (w+1) := 0
  j : Fin (w+1) := 0
  k : Fin (w+1) := 0
  target : Fin 5 := 0
  boot : List (Op p (w+1)) := []
  pre : List (Op p (w+1)) := []
  test : List (Op p (w+1)) := []
  post : List (Op p (w+1)) := []
  tail : List (Op p (w+1)) := []
  probes : List (Segment p (w+1)) := []

namespace Reader

def count (s : Reader p w) :=
  s.boot.length + s.pre.length + s.test.length + s.post.length + s.tail.length +
    (s.probes.map (fun a => a.size + 1)).sum

def add (s : Reader p w) (g : Op p (w+1)) : Reader p w :=
  match s.target with
  | 0 => {s with boot := g::s.boot}
  | 1 => {s with pre := g::s.pre}
  | 2 => {s with test := g::s.test}
  | 3 => {s with post := g::s.post}
  | 4 => {s with tail := g::s.tail}

def close (s : Reader p w) : Reader p w :=
  {s with pre:=[],test:=[],post:=[], probes:=⟨s.pre,s.test,s.post,s.i⟩ :: s.probes}

/-- 0–3 move or reset wire cursors, 4–13 issue gates, 14–18
select an output block and 19 completes the current oracle segment. The final three
operations access individual response wires. -/
def step (s : Reader p w) (x : Token p) : Reader p w :=
  match x.1 with
  | .incA => {s with i := s.i + 1}
  | .incB => {s with j := s.j + 1}
  | .incC => {s with k := s.k + 1}
  | .reset => {s with i := 0,j:=0,k:=0}
  | .flip => s.add (.localGate (.x s.i))
  | .cx => s.add (.localGate (.cx s.i s.j))
  | .ccx => s.add (.localGate (.ccx s.i s.j s.k))
  | .had => s.add (.localGate (.had s.i))
  | .t => s.add (.localGate (.t s.i))
  | .tdg => s.add (.localGate (.tdg s.i))
  | .read => s.add (.localGate (.read x.2.1 s.i))
  | .swap => s.add (.localGate (.swap x.2.1 x.2.2 s.i))
  | .expand => s.add .shared
  | .hash => s.add .privateHash
  | .boot => {s with target := 0}
  | .pre => {s with target := 1}
  | .test => {s with target := 2}
  | .post => {s with target := 3}
  | .tail => {s with target := 4}
  | .close => s.close
  | .tap => s.add (.tap (ReplyPin.decode x.2.1) s.i)
  | .poke => s.add (.drive none (ReplyPin.decode x.2.1) s.i)
  | .shear => s.add (.drive (some (ReplyPin.decode x.2.1)) (ReplyPin.decode x.2.2) s.i)

theorem add_count (s : Reader p w) (g) : (s.add g).count = s.count + 1 := by
  unfold add
  split <;> simp only [count,List.length_cons] <;> omega

theorem close_count (s : Reader p w) : s.close.count = s.count + 1 := by
  simp only [close,count,List.length_nil,List.map_cons,List.sum_cons,Segment.size]
  omega

theorem step_count (s : Reader p w) (x : Token p) : (s.step x).count ≤ s.count+1 := by
  unfold step
  split <;> first | rw [add_count] | rw [close_count] | exact Nat.le_succ _

theorem read_count (s : Reader p w) (xs : List (Token p)) :
    (xs.foldl step s).count ≤ s.count + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by have := s.step_count x; omega)

def script (s : Reader p w) : Assembly.Script p (Register p (w+1)) :=
  ⟨initial p _,block s.boot.reverse,s.probes.reverse.map Segment.emit,
    block s.tail.reverse,probeBit p s.i⟩

theorem small (s : Reader p w) {r : ℕ} (h : s.count ≤ r) : s.script.Small (r+1) := by
  unfold count at h
  constructor
  · exact (block_size s.boot.reverse).le.trans (by rw [List.length_reverse]; omega)
  · exact (block_size s.tail.reverse).le.trans (by rw [List.length_reverse]; omega)
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have le : v.size+1 ≤ (s.probes.map (fun a => a.size+1)).sum := by
      apply List.single_le_sum (fun _ _ => Nat.zero_le _) _
      exact List.mem_map.mpr ⟨v,List.mem_reverse.mp hv,rfl⟩
    have ge : v.size+1 ≤ r := by omega
    unfold Segment.size at ge
    exact ⟨(block_size v.pre.reverse).le.trans (by rw [List.length_reverse]; omega),
      (block_size v.test.reverse).le.trans (by rw [List.length_reverse]; omega),
      (block_size v.post.reverse).le.trans (by rw [List.length_reverse]; omega)⟩
end Reader

def parse (w : ℕ) (xs : List (Token p)) : Assembly.Script p (Register p (w+1)) :=
  (xs.foldl Reader.step ({} : Reader p w)).script

theorem parse_small (w : ℕ) (xs : List (Token p)) {r : ℕ} (h : xs.length ≤ r) :
    (parse w xs).Small (r+1) :=
  Reader.small _ ((({} : Reader p w).read_count xs).trans (by simpa [Reader.count] using h))

end
end Frodo.Security.SeedOnly.UniformGate

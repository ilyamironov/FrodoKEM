import RouteEmbedRun
import SynthReaderGate
import SynthReaderUniform

/-! Binary serialization and parsing on an arbitrary positive board.
The number of rows and the operation budget can both vary with the input.
Neither the interpreter nor its bound is specialized to a fixed profile.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Demand.Binary (encode price frontEnd front_bound)

def tokens : {w : ℕ} → List (Op p w) → List (Token p)
  | 0, _ => []
  | _+1, xs => UniformGate.Placement.tokens xs

def bits (xs : List (Op p w)) := encode (tokens xs)

def cap (p : Profile) (w t : ℕ) := ((3*w+6)*(t+1))*(23+2*portWidth p)

def recover (p : Profile) : (w : ℕ) → ℕ → List Bool → Option (Program p (Register p w) × ℕ)
  | 0, _, _ => none
  | a+1, g, bs => (frontEnd p a g bs).map (fun o => (o.1.boot,o.2))

def charge (xs : List (Op p w)) (g : ℕ) :=
  (tokens xs).length * price p (w-1) g

theorem bits_le (xs : List (Op p w)) (h : xs.length ≤ t) :
    (bits xs).length ≤ cap p w t := by
  rw [bits, Demand.Binary.encoded_size]
  apply Nat.mul_le_mul_right
  cases w with
  | zero => exact Nat.zero_le _
  | succ w =>
    exact (UniformGate.Placement.tokens_le xs).trans
      (Nat.mul_le_mul (by omega) (Nat.succ_le_succ h))

theorem recover_bits {g : ℕ} (xs : List (Op p w)) (hw : 0 < w) (len : (bits xs).length ≤ g) :
    recover p w g (bits xs) = some (block xs, charge xs g) ∧
    charge xs g ≤ g * (4 * slot p (w-1) g) ∧
    (tokens xs).length * slot p (w-1) g ≤ g * slot p (w-1) g := by
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨parse_ok,ht,hs⟩ := front_bound w g (tokens xs) len
    refine ⟨?_,ht,hs⟩
    rw [recover, bits, parse_ok, Option.map_some, tokens, UniformGate.Placement.parsed]
    rfl

structure Batch (p : Profile) (w m t : ℕ) where
  rows : Fin m → List (Op p w)
  positive : 0 < w
  bound : ∀ i, (rows i).length ≤ t

/-- The finite-control interpreter is identical for all profiles. -/
def printAt (n : ℕ) (x : List Bool) :=
  Directory.output Tag.flip Gate.move x n (Directory.numeral x n 2) (Directory.numeral x n 1)

/-- Keep the checked machine behind its uniform interface. This avoids
normalizing the large finite-state implementation in dependent types. -/
opaque reader : Uniform raw printAt := Directory.machine Tag.flip Gate.move

def scale (p : Profile) (w m t : ℕ) := Gate.capacity p w m t + 6

def storage (p : Profile) (w m t : ℕ) :=
  let g := scale p w m t
  (m+1) * (5*(t+6)+1) * (g+g)

def readTime (p : Profile) (w m t : ℕ) :=
  let g := cap p w t
  reader.time (scale p w m t) + g * (4 * slot p (w-1) g)

def readSpace (p : Profile) (w m t : ℕ) :=
  let g := cap p w t
  reader.space (scale p w m t) (storage p w m t) + g * slot p (w-1) g

namespace Batch
variable (a : Batch p w m t)

def instructions : Directory.Catalog Tag m t (Gate.capacity p w m t) where
  rows i := (a.rows i).map Gate.entry
  length i := by rw [List.length_map]; exact a.bound i
  fits := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  bounded i x h := by
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp h
    exact Gate.bounded op m t

theorem tag_fits (p : Profile) (w m t : ℕ) : Fintype.card Tag ≤ Gate.capacity p w m t := by
  rw [show Fintype.card Tag = 23 by decide, Gate.capacity]
  omega

theorem slot_fits (p : Profile) (w t : ℕ) (i : Fin m) : i.val+1 ≤ Gate.capacity p w m t+6 := by
  unfold Gate.capacity
  omega

def directory (i : Fin m) := a.instructions.extend Tag.flip (Gate.fixed p)
  (tag_fits p w m t) (Gate.fixed_le p w m t) (i.val+1) (slot_fits p w t i)

def tape (i : Fin m) := (a.directory i).tape

def read (i : Fin m) :=
  let s := scale p w m t
  recover p w (cap p w t) (reader.machine.run s (a.tape i) (reader.time s)).output

theorem tape_length (i : Fin m) : (a.tape i).length = storage p w m t :=
  (a.directory i).tape_length

/-- All row requests use exactly one immutable gate image after the
header. Neither the selected gates nor their literal fields are moved
to the beginning of the input for a particular request. -/
theorem same_program (i j : Fin m) :
    let g := scale p w m t
    let header := (5*(t+6)+1)*(g+g)
    (a.tape i).drop header = (a.tape j).drop header :=
  a.instructions.same_program Tag.flip (Gate.fixed p) (tag_fits p w m t)
    (Gate.fixed_le p w m t) _ (slot_fits p w t i) _ (slot_fits p w t j)

theorem assembled (i : Fin m) : printAt (scale p w m t) (a.tape i) = bits (a.rows i) := by
  obtain ⟨addr,limit⟩ := a.instructions.metadata Tag.flip (Gate.fixed p) (tag_fits p w m t)
    (Gate.fixed_le p w m t) _ (slot_fits p w t i)
  have h := a.instructions.extended_output Tag.flip (Gate.fixed p) (tag_fits p w m t)
    (Gate.fixed_le p w m t) _ (slot_fits p w t i) Gate.move i
  have h' : printAt (scale p w m t) (a.tape i) = Directory.output Tag.flip Gate.move
      (a.tape i) (scale p w m t) (t+6) (i.val+1) :=
    congrArg₂ (Directory.output Tag.flip Gate.move (a.tape i) (scale p w m t)) limit addr
  refine h'.trans (h.trans ?_)
  cases w with
  | zero => exact False.elim (Nat.lt_irrefl _ a.positive)
  | succ w => exact Gate.assembly (a.rows i)

theorem emitted (i : Fin m) :
    let s := scale p w m t
    reader.machine.emits s (a.tape i) (reader.time s) (bits (a.rows i)) := by
  intro s
  rw [← a.assembled i]
  exact reader.generates s (a.tape i)

theorem correct (i : Fin m) :
    a.read i = some (block (a.rows i),charge (a.rows i) (cap p w t)) := by
  unfold read
  dsimp only
  rw [(a.emitted i).2]
  exact (recover_bits _ a.positive (bits_le _ (a.bound i))).1

theorem cost (i : Fin m) :
    let g := cap p w t
    let s := scale p w m t
    let xs := a.rows i
    reader.time s + charge xs g ≤ readTime p w m t ∧
    ∀ k ≤ reader.time s, (reader.machine.run s (a.tape i) k).space +
      (tokens xs).length * slot p (w-1) g ≤ readSpace p w m t := by
  intro g s xs
  obtain ⟨_,ht,hs⟩ := recover_bits xs a.positive (bits_le _ (a.bound i))
  unfold readTime readSpace
  exact ⟨Nat.add_le_add_left ht _,fun k hk =>
    Nat.add_le_add ((reader.machine.run_space s (a.tape i) k).trans
      (reader.machine.space_mono (a.tape_length i).le hk)) hs⟩

end Batch

theorem cap_poly {P : ℕ → Profile} {W T : ℕ → ℕ}
    (hw : Poly W) (ht : Poly T) (hp : Poly (fun n => portWidth (P n))) :
    Poly fun n => cap (P n) (W n) (T n) :=
  ((((Poly.const 3).mul hw).add (Poly.const 6)).mul (ht.add (Poly.const 1))).mul
    ((Poly.const 23).add ((Poly.const 2).mul hp))

theorem cost_poly {P : ℕ → Profile} {W T M : ℕ → ℕ}
    (hw : Poly W) (ht : Poly T) (hm : Poly M) (hp : Poly (fun n => portWidth (P n))) :
    Poly (fun n => storage (P n) (W n) (M n) (T n)) ∧
    Poly (fun n => readTime (P n) (W n) (M n) (T n)) ∧
    Poly (fun n => readSpace (P n) (W n) (M n) (T n)) := by
  let g := fun n => cap (P n) (W n) (T n)
  let s := fun n => slot (P n) (W n-1) (g n)
  have hg : Poly g := cap_poly hw ht hp
  have hw' : Poly fun n => W n - 1 := hw.of_le fun _ => Nat.sub_le _ _
  have hs : Poly s :=
    ((((Poly.const 23).add ((Poly.const 2).mul hp)).add
      ((Poly.const 3).mul (hw'.add (Poly.const 1)))).add (Poly.const 5)).add
        (hg.add (Poly.const 1))
  have five := Poly.const 5
  have six := Poly.const 6
  have one := Poly.const 1
  have cell : Poly fun n => scale (P n) (W n) (M n) (T n) :=
    (((hm.add hw).add ht).add ((Poly.const 23).add ((Poly.const 2).mul hp))).add six
  have store : Poly fun n => storage (P n) (W n) (M n) (T n) :=
    ((hm.add one).mul ((five.mul (ht.add six)).add one)).mul (cell.add cell)
  have clock := reader.polynomial.comp cell
  have pre := ((cell.add store).add (Poly.const 3)).add ((Poly.const 2).mul clock)
  have space := ((Poly.const (reader.machine.states+1)).add ((Poly.const 3).mul pre)).add
    ((Poly.const (symbolWidth Bool+1)).mul clock)
  exact ⟨store,clock.add (hg.mul ((Poly.const 4).mul hs)),space.add (hg.mul hs)⟩

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader

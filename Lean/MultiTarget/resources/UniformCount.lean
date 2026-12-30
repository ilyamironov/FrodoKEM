import UniformTariff
import UniformInput
import MonitorCost

/-! A single description bound pays for all of the segments together.
Every token emits at most one gate or one probe delimiter. The primitive
costs are obtained from the actual work of the two sweeps and reflections. -/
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
open UniformCircuit
open Figure5LimitedEncoding (bits)

private theorem segment_le (s : Segment p (w+1)) :
    Assembly.Cell.cost 1 1 1 s.emit ≤ 2*s.size + 4 := by
  change (block s.pre.reverse).leaves + 2*(block s.test.reverse).leaves +
    (block s.post.reverse).leaves ≤ _
  have hp := block_size s.pre.reverse
  have ht := block_size s.test.reverse
  have hr := block_size s.post.reverse
  rw [List.length_reverse] at hp ht hr
  unfold Segment.size
  omega

private theorem sweep_le (xs : List (Segment p (w+1))) :
    2*((xs.map Segment.emit).map (Assembly.Cell.cost 1 1 1)).sum + 2*xs.length ≤
      10*(xs.map (fun s => s.size+1)).sum := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    have := segment_le s
    omega

def pass (g : ℕ) := 10*g + 7

theorem pass_bound (w t : ℕ) (xs : List (Token p)) :
    ((parse w xs).compile t).program.leaves ≤ pass xs.length := by
  let s := xs.foldl Reader.step ({} : Reader p w)
  have h : s.count ≤ xs.length := by
    simpa [Reader.count, s] using ({} : Reader p w).read_count xs
  change (s.script.compile t).program.weighted 1 1 1 ≤ _
  rw [Assembly.Script.compile_cost]
  change (block s.boot.reverse).leaves +
    2*(((s.probes.reverse.map Segment.emit).map (Assembly.Cell.cost 1 1 1)).sum +
      (block s.tail.reverse).leaves) + (2*(s.probes.reverse.map Segment.emit).length+4)*1 ≤ _
  have hs := sweep_le s.probes.reverse
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hs
  have hb := block_size s.boot.reverse
  have he := block_size s.tail.reverse
  rw [List.length_reverse] at hb he
  simp only [List.length_map,List.length_reverse,List.map_reverse,List.sum_reverse,pass]
  unfold Reader.count at h
  omega

/-- Per-call worst case. This includes the computed address predicate and
its uncomputation. A shared tagged XOR is a single external operation. -/
def unitCost (p : Profile) (t w q : ℕ) := rate p t w + queryWork q (bits p)

theorem physical_bound (t w g q j : ℕ) (xs : List (Token p)) (len : xs.length ≤ g)
    (seed : Coins p q) :
    physical w t q j xs ≤ ((2*j+1)*pass g + 2*j)*unitCost p t w q := by
  let a := ((parse w xs).compile t).program
  let k := unitCost p t w q
  have leaves : a.leaves ≤ pass g :=
    (pass_bound w t xs).trans (by unfold pass; omega)
  have hk : 1 ≤ k := by unfold k unitCost rate localRate; omega
  have pr : (a.lower (eval seed)).charge 1 k ≤ pass g * k := by
    rw [a.leaves_eq (eval seed)] at leaves
    rw [Shared.Circuit.price, Shared.classicalWork]
    refine le_trans ?_ (Nat.mul_le_mul_right k leaves)
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
  refine (physical_le w t q j xs seed).trans ?_
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_cost,add_mul _ (2*j) (unitCost p t w q),mul_assoc _ (pass g)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ pr) _

/-- The source size, segment count and all width parameters are external
unary sizes. No instruction count can depend on the private tapes. -/
structure Schedule (p : Profile) (u c v : ℕ → ℕ) where
  words : ∀ n, Wire.PublicData p (u n) (c n) → List (Token p)
  uniform : Uniform (fun _ => publicInput) words
  widthGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (v n) true)
  boundGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (uniform.time n) true)

namespace Schedule
variable {u c v : ℕ → ℕ} (a : Schedule p u c v)

def build (n : ℕ) (z : Wire.PublicData p (u n) (c n)) := parse (v n) (a.words n z)

def code (t n : ℕ) (z : Wire.PublicData p (u n) (c n)) := (a.build n z).compile t

include a in
theorem width_poly : Poly v := by
  simpa using a.widthGen.output_poly (fun _ => ())

theorem code_size (t n : ℕ) (z : Wire.PublicData p (u n) (c n)) :
    (a.code t n z).program.leaves ≤ pass (a.uniform.time n) :=
  (pass_bound _ _ _).trans (by have := a.uniform.length n z; unfold pass; omega)

theorem calls (t n : ℕ) (z : Wire.PublicData p (u n) (c n)) :
    (a.code t n z).program.calls ≤ pass (a.uniform.time n) := by
  rw [Program.weighted_calls]
  exact (Program.weighted_le _ le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans (a.code_size t n z)

theorem pass_poly : Poly fun n => pass (a.uniform.time n) :=
  ((Poly.const 10).mul a.uniform.polynomial).add (Poly.const 7)

end Schedule
end
end Frodo.Security.SeedOnly.UniformGate

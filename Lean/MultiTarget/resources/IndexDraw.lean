import IndexCacheMeter
import LazyJoint
import UniformDraw

/-! Every fresh cache cell, initial fallback vector, challenge message,
salt and session key can be sampled by a fixed number of ordinary fair
coin tosses. Private draws requested by the source and the challenger's
own coins are separate. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed.Draw
open Games OracleComp DeferredSampling Figure5Profile
open UCCAAverage (uniform_mass)
open Frodo.KEM (Profile)
open SeedOnly.UniformGate (byteDraw together repeated)
open scoped Classical
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 6500

abbrev Word (n : ℕ) := Fin n → Bool

/-- Generate one bit and continue on the remaining wires. The second
component counts calls to the fair coin. -/
def binary : (n : ℕ) → ProbComp (Word n) × ℕ
  | 0 => (pure (fun _ => false),0)
  | n+1 =>
    let tail := binary n
    ((Games.uniform Bool >>= fun b => (fun f => Fin.cons b f) <$> tail.1),tail.2+1)

theorem binary_cost (n : ℕ) : (binary n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binary,ih]

theorem binary_mass {Y : Type} (n : ℕ) (f : Word n → ProbComp Y) (y : Y) :
    (probOutput ((binary n).1 >>= f) y).toReal =
      mean (fun z => (probOutput (f z) y).toReal) := by
  induction n with
  | zero =>
    rw [binary]
    simp only [pure_bind]
    have eq (z : Word 0) : z = fun _ => false := Subsingleton.elim _ _
    symm
    exact (congrArg mean (funext fun z => congrArg (fun x => (probOutput (f x) y).toReal)
      (eq z))).trans (mean_const _)
  | succ n ih =>
    let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
    rw [←mean_reindex e,mean_prod]
    simp only [binary,bind_assoc,uniform_mass,bind_map_left,ih]
    rfl

variable {A Y : Type} [Fintype A] [Nonempty A] {n : ℕ}

def sample (e : Word n ≃ A) : ProbComp A := e <$> (binary n).1

theorem sample_mass (e : Word n ≃ A) (f : A → ProbComp Y) (y : Y) :
    probOutput (sample e >>= f) y = probOutput (Games.uniform A >>= f) y := by
  apply (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp
  rw [sample,bind_map_left,binary_mass,uniform_mass]
  exact mean_reindex e (fun x => (probOutput (f x) y).toReal)

theorem sample_eq (e : Word n ≃ A) :
    (evalDist (sample e)).run = (evalDist (Games.uniform A)).run := by
  apply evalDist_ext_probEvent
  intro y
  simpa using sample_mass e (fun x => pure x) y

abbrev Payload (p : Profile) := Lazy.Cell (Field p) (Seed p) (Field p) (Field p)
def cellBits (p : Profile) :=
  p.secBytes*8 + (p.seedSEBytes*8 + (p.secBytes*8 + p.secBytes*8))
def field (p : Profile) : Word (p.secBytes*8) ≃ Field p := byteDraw _
def salt (p : Profile) : Word (p.saltBytes*8) ≃ Salt p := byteDraw _
def fallback (p : Profile) (u : ℕ) : Word (u*(p.secBytes*8)) ≃ (Fin u → Field p) :=
  repeated (field p) u
def cell (p : Profile) : Word (cellBits p) ≃ Payload p :=
  together (field p) (together (byteDraw p.seedSEBytes) (together (field p) (field p)))

theorem laws (p : Profile) (u : ℕ) :
    (evalDist (sample (field p))).run = (evalDist (Games.uniform (Field p))).run ∧
    (evalDist (sample (salt p))).run = (evalDist (Games.uniform (Salt p))).run ∧
    (evalDist (sample (fallback p u))).run = (evalDist (Games.uniform (Fin u → Field p))).run ∧
    (evalDist (sample (cell p))).run = (evalDist (Games.uniform (Payload p))).run :=
  ⟨sample_eq _,sample_eq _,sample_eq _,sample_eq _⟩

/-- One full reserve per challenge whose sampling starts. An overlap
may stop execution before its final key draw. -/
def total (p : Profile) (u fresh challenges : ℕ) :=
  (binary (u*(p.secBytes*8))).2 + fresh * (binary (cellBits p)).2 +
    challenges * (2*(binary (p.secBytes*8)).2 + (binary (p.saltBytes*8)).2)

theorem cellBits_standard (p : Profile) (std : p.variant = .standard) :
    cellBits p = 5*(8*p.secBytes) := by
  simp only [cellBits,Profile.seedSEBytes,std]
  ring

theorem total_standard (p : Profile) (std : p.variant = .standard)
    (u fresh challenges : ℕ) :
    total p u fresh challenges = (u + 5*fresh + 4*challenges)*(8*p.secBytes) := by
  simp only [total,binary_cost,cellBits_standard p std,Profile.saltBytes,std]
  ring

theorem total_le (p : Profile) (std : p.variant = .standard)
    {u : ℕ} {M C : Type} [Fintype C]
    {a : Lazy.Tree (Payload p) u M C} {n c m : ℕ}
    (r : Counted a .empty) (bound : Lazy.Bound a n) (hc : c ≤ m) :
    total p u r.fresh c ≤ (u+5*n+4*m)*(8*p.secBytes) := by
  rw [total_standard p std]
  have := (r.bound bound).2.2.1
  exact Nat.mul_le_mul_right _ (by omega)

end
end Frodo.Security.Figure5Matching.Resources.Indexed.Draw

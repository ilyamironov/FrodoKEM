import MatRowAddress
import PhysCompile
import Mathlib.Data.List.OfFn

/-! A uniform monitor can read a bank obtained by looking up the public
seeds. The description machine receives the original public input followed
by those rows. Neither a setup index nor a generator implementation is
part of its input. Programs independent of the bank can skip the reads. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

abbrev Packet (p : Profile) (u c : ℕ) :=
  Wire.PublicData p u c × (Fin u → Matrix p)

def serial {u c : ℕ} (readCache : Bool) (z : Packet p u c) : List Bool :=
  if readCache then publicInput z.1 ++ List.ofFn (encodeCache p u z.2)
  else publicInput z.1

theorem serial_exact {u c : ℕ} (readCache : Bool) (z : Packet p u c) :
    (serial readCache z).length =
      inputSize p u c + (if readCache then u*(p.n*(p.n*p.d)) else 0) := by
  cases readCache <;> simp [serial, publicInput_exact]

theorem serial_injective {u c : ℕ} : Function.Injective (@serial p u c true) := by
  intro x y h
  obtain ⟨h₁,h₂⟩ := List.append_inj
    (show publicInput x.1 ++ List.ofFn (encodeCache p u x.2) =
          publicInput y.1 ++ List.ofFn (encodeCache p u y.2) from h)
    ((publicInput_exact x.1).trans (publicInput_exact y.1).symm)
  exact Prod.ext (publicInput_injective h₁) ((encodeCache p u).injective (List.ofFn_injective h₂))

structure Schedule (p : Profile) (u c v : ℕ → ℕ) where
  readCache : Bool
  words : ∀ n, Packet p (u n) (c n) → List (Token p)
  uniform : Uniform (fun _ => serial readCache) words
  widthGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (v n) true)
  boundGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (uniform.time n) true)

namespace Schedule
variable {u c v : ℕ → ℕ} (a : Schedule p u c v)

def prepare (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) : Packet p (u n) (c n) :=
  (z, if a.readCache then ((Port.fill A z.keys).perm (Port.blank p,empty p (u n))).2 else empty p (u n))

theorem serial_prepare (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    serial a.readCache (a.prepare n A z) = serial a.readCache (z, registered A z.keys) := by
  cases h : a.readCache <;> simp [serial,prepare,h,Port.fill_clean]

/-- Determinism forces schedules omitting the cache to ignore the second
component, even if the abstract specification of their output mentions it. -/
theorem words_eq (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    a.words n (a.prepare n A z) = a.words n (z, registered A z.keys) := by
  have h := (a.uniform.generates n (a.prepare n A z)).2
  rw [a.serial_prepare] at h
  exact h.symm.trans (a.uniform.generates n (z, registered A z.keys)).2

def build (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :=
  parse (v n) (a.words n (a.prepare n A z))

theorem build_eq (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    a.build n A z = parse (v n) (a.words n (z, registered A z.keys)) := by
  rw [build, words_eq]

theorem build_local (n : ℕ) (A B : Oracle p) (z : Wire.PublicData p (u n) (c n))
    (h : ∀ i, A (z.keys i).seedA = B (z.keys i).seedA) :
    a.build n A z = a.build n B z := by
  rw [a.build_eq,a.build_eq,show registered A z.keys = registered B z.keys from funext h]

def code (t n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :=
  (a.build n A z).compile t

include a in
theorem width_poly : Poly v := by
  simpa using a.widthGen.output_poly (fun _ => ())

theorem code_size (t n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    (a.code t n A z).program.leaves ≤ pass (a.uniform.time n) :=
  (pass_bound _ _ _).trans
    (by have := a.uniform.length n (a.prepare n A z); unfold pass; omega)

theorem calls (t n : ℕ) (A : Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    (a.code t n A z).program.calls ≤ pass (a.uniform.time n) := by
  rw [Program.weighted_calls]
  exact (Program.weighted_le _ le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans (a.code_size t n A z)

theorem pass_poly : Poly fun n => pass (a.uniform.time n) :=
  ((Poly.const 10).mul a.uniform.polynomial).add (Poly.const 7)

def lift (b : UniformGate.Schedule p u c v) : Schedule p u c v where
  readCache := false
  words n z := b.words n z.1
  uniform := ⟨b.uniform.machine, b.uniform.time, b.uniform.polynomial,
    fun n z => b.uniform.generates n z.1⟩
  widthGen := b.widthGen
  boundGen := b.boundGen

theorem lift_build (b : UniformGate.Schedule p u c v) (n : ℕ) (A : Oracle p) :
    (lift b).build n A = b.build n := rfl

end Schedule

variable {users caps work wires : ℕ → ℕ} {X : Type}
    (a : Source.Family p users work) (b : Schedule p users caps wires)
    (base : X → Ietf.Primitives) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
    [LinearOrder (Derive p)]

/-- The column obligation, independent of the syntax of the physical gates. -/
def Monitor.Corresponds {cap : ℕ} [NeZero cap] {K : Type} [Fintype K]
    (build : Oracle p → Wire.PublicData p (users n) cap → Assembly.Script p K) : Prop :=
  ∀ x, Refines (build (ofBase p (base x))) (base x) (a.strategy n)
    (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (a.fit n)

/-- For the original finite alphabet the builder must be a parsed uniform tape. -/
def Corresponds : Prop :=
  Monitor.Corresponds a base n (b.build n)

theorem of_uniform (old : UniformGate.Schedule p users caps wires)
    (ok : UniformGate.Corresponds a old base n) :
    Corresponds a (Schedule.lift old) base n := ok

theorem of_monitor {w : ℕ} (src : List (Source.Opcode p))
    {old : UniformGate.Schedule p users caps (fun _ => Physical.wires p w (src.length+1))}
    (ok : Physical.monitor p users caps w src = some old) :
    Corresponds (Physical.Printer.family p users w src) (Schedule.lift old) base n :=
  of_uniform _ _ _ _ (Physical.corresponds src base n ok)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle

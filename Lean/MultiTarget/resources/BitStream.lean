import BitParser
import BitTransduce
import BitMachines

/-! Binary schedules for the full register machine. The description machine
halts on its own. Its proof of running time is distinct from the unary
clock used to limit the number of *instructions*. In particular, serial
transmission does not increase the number of oracle queries budgeted. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}


structure Target (p : Profile) (u c v : ℕ → ℕ) where
  readCache : Bool
  words : ∀ n, Packet p (u n) (c n) → List (Token p)
  output : Uniform (fun _ => serial readCache)
    (fun n z => Demand.Binary.encode (words n z))
  widthGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (v n) true)
  clock : ℕ → ℕ
  clockGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (clock n) true)
  fit : ∀ n z, (words n z).length ≤ clock n

namespace Target
variable (b : Target p u c v)
open Demand.Binary

def packet (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) : Packet p (u n) (c n) :=
  (z, if b.readCache then ((Port.fill A z.keys).perm (Port.blank p,empty p (u n))).2
    else empty p (u n))

def raw (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) : List Bool :=
  let m := b.output
  (m.machine.run n (serial b.readCache (b.packet n A z)) (m.time n)).output

def loaded (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :=
  frontEnd p (v n) (unaryValue b.clockGen n) (b.raw n A z)

def build (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :=
  ((b.loaded n A z).getD (parse (p:=p) (v n) [],0)).1

def decoded (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :=
  (scan p (unaryValue b.clockGen n) (b.raw n A z)).getD []

def code (t n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) := (b.build n A z).compile t

theorem raw_eq (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    b.raw n A z = encode (b.words n (b.packet n A z)) :=
  (b.output.generates n _).2

theorem halted (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) (extra : ℕ) :
    b.output.machine.emits n (serial b.readCache (b.packet n A z)) (b.output.time n + extra)
      (b.raw n A z) := by
  rw [raw_eq]
  exact b.output.machine.emits_more (b.output.generates n _) extra

theorem generated (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    let xs := b.words n (b.packet n A z)
    b.loaded n A z = some (parse (v n) xs,xs.length*price p (v n) (b.clock n)) ∧
    b.decoded n A z = xs := by
  intro xs
  simp only [loaded,decoded,unaryValue_eq,raw_eq,scan_encoded _ _ (b.fit n _),Option.getD_some]
  exact ⟨run _ _ _ (b.fit n _),rfl⟩

theorem build_eq (n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    b.build n A z = parse (v n) (b.words n (z,registered A z.keys)) := by
  have same : serial b.readCache (b.packet n A z) =
      serial b.readCache (z, registered A z.keys) := by
    cases h : b.readCache <;> simp [serial,packet,h,Port.fill_clean]
  have eq := (b.output.generates n (b.packet n A z)).2
  rw [same] at eq
  have wordsEq := Demand.Binary.injective (eq.symm.trans (b.output.generates n
    (z,registered A z.keys)).2)
  rw [build,(b.generated n A z).1,wordsEq]
  rfl

theorem calls (t n : ℕ) (A : Oracle p) (z : PublicData p (u n) (c n)) :
    (b.code t n A z).program.calls ≤ pass (b.clock n) := by
  rw [code,build_eq,Program.weighted_calls]
  exact (Program.weighted_le _ le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans
    ((pass_bound _ _ _).trans (by unfold pass; have := b.fit n (z,registered A z.keys); omega))

include b in
theorem width_poly : Poly v := by
  simpa using b.widthGen.output_poly (fun _ => ())

theorem clock_poly : Poly b.clock := by
  simpa using b.clockGen.output_poly (fun _ => ())

def convert (s : Schedule p u c v) : Target p u c v where
  readCache := s.readCache
  words := s.words
  output := Serial.Expand.uniform (stride p) token token_size s.uniform
  widthGen := s.widthGen
  clock := s.uniform.time
  clockGen := s.boundGen
  fit := s.uniform.length

theorem expansion (s : Schedule p u c v) (n : ℕ) :
    (convert s).output.machine.states = s.uniform.machine.states * (stride p+1) ∧
    (convert s).output.time n = (stride p+1)*s.uniform.time n ∧
    (convert s).clock n = s.uniform.time n := ⟨rfl,rfl,rfl⟩

theorem convert_build (s : Schedule p u c v) (n : ℕ) (A : Oracle p) :
    (convert s).build n A = s.build n A := by
  funext z
  rw [build_eq,Schedule.build_eq]
  rfl

theorem convert_code (s : Schedule p u c v) (t n : ℕ) (A : Oracle p) :
    (convert s).code t n A = s.fromMachine t n A := by
  rw [Schedule.fromMachine_eq]
  funext z
  rw [code,convert_build]
  rfl

end Target

variable (a : Source.Family p u w) {X : Type} (base : X → Ietf.Primitives)
  (n : ℕ) [LinearOrder (Derive p)] [NeZero (u n)] [NeZero (c n)]

def Corresponds (b : Target p u c v) :=
  MatrixOracle.Monitor.Corresponds a base n (b.build n)

theorem convert_corresponds (s : Schedule p u c v) (ok : MatrixOracle.Corresponds a s base n) :
    Corresponds a base n (Target.convert s) := by
  intro x
  rw [Target.convert_build]
  exact ok x

theorem output_eq (b : Target p u c v) (ok : Corresponds a base n b)
    (x : X) (T : Table p) (z : Shared.Input p (u n) (c n)) (mode : Public.Mode) :
    setupTest a c n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    (fullMachine (b.code (probes a n) n (ofBase p (base x))) z).output T mode := by
  have e := Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts)
  unfold setupTest
  rw [← e]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed

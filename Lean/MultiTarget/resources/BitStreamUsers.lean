import BitShortRowsPhysical

/-! Reuse the actual unary output of the public size generator. This
allows an arbitrary user-count function without interpreting the outer
index as the number of public keys. We charge a full input copy at the
interface between the two fixed finite controls. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch.Indexed
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ → ℕ} (s : Sizes u c) (n : ℕ)
  (cache : Bool) (z : Packet p (u n) (c n))

def marks := (s.users.machine.run n [] (s.users.time n)).output

theorem marks_eq : marks s n = List.replicate (u n) true :=
  (s.users.generates n ()).2

def start : Config (machine p false).states Bool :=
  ⟨some (machine p false).start,
    UniformCircuit.Tape.load (marks s n ++ false :: serial cache z),.blank,[]⟩

def stage (t : ℕ) := (machine p false).fromConfig t (start s n cache z)

def inputLen (p : Profile) (cache : Bool) (u c : ℕ) :=
  inputSize p u c + (if cache then u*(p.n*(p.n*p.d)) else 0)

def ticks (p : Profile) (cache : Bool) :=
  s.users.time n + (u n+1+inputLen p cache (u n) (c n)) + steps p false (u n)

def space (p : Profile) (cache : Bool) :=
  s.users.space n 0 + (machine p false).space (u n) (inputLen p cache (u n) (c n))
    (steps p false (u n))

theorem stage_eq (t : ℕ) :
    stage s n cache z t = (machine p false).run (u n) (serial cache z) t := by
  rw [stage,start,marks_eq]
  rfl

theorem printed :
    let g := stage s n cache z (steps p false (u n))
    g.state = none ∧ g.output = stream z.1.keys ∧ g.output.length = dataSize p (u n) := by
  rw [stage_eq]
  have h := serial_emit false (u n) cache (c:=c n) (p:=p) z
  exact ⟨h.1,h.2,h.2 ▸ stream_length z.1.keys⟩

theorem limits (i j : ℕ) (hi : i ≤ s.users.time n) (hj : j ≤ steps p false (u n)) :
    i + (marks s n ++ false :: serial cache z).length + j ≤ ticks s n p cache ∧
    (s.users.machine.run n [] i).space + (stage s n cache z j).space ≤ space s n p cache := by
  rw [stage_eq,marks_eq,List.length_append,List.length_replicate,List.length_cons,serial_exact]
  constructor
  · unfold ticks inputLen
    omega
  · refine Nat.add_le_add (s.users.space_bound n () le_rfl hi)
      (((machine p false).run_space _ _ _).trans ((machine p false).space_mono ?_ hj))
    exact (serial_exact cache z).le

theorem parsed (w t d j : ℕ) :
    let bs := (stage s n cache z (steps p false (u n))).output
    let a := Rows.slots p (u n) + w
    decode p (u n) w bs = (some (Rows.code z.1.keys w),dataSize p (u n)) ∧
    script p (u n) w bs = some (parse a (Rows.tape z.1.keys w)) ∧
    ((parse a (Rows.tape z.1.keys w)).compile t).program.calls = 2*u n ∧
    physical a t d j (Rows.tape z.1.keys w) ≤ ceiling p (u n) w d j := by
  rw [(printed s n cache z).2.1]
  exact ⟨roundtrip _ _,script_eq _ _,(compiled _ _ _).2,
    (physical_exact _ _ _ _ _).le.trans (primitives_le _ _ _ _ _)⟩

theorem polynomial (p : Profile) (cache : Bool) :
    Poly (fun n => ticks s n p cache) ∧ Poly (fun n => space s n p cache) := by
  obtain ⟨hu,hc⟩ := s.polynomial
  have hp : Poly (fun n => inputLen p cache (u n) (c n)) :=
    (inputSize_poly p hu hc).add ((hu.mul (Poly.const (p.n*(p.n*p.d)))).of_le
      (fun n => show (if cache then u n*(p.n*(p.n*p.d)) else 0) ≤ _ from by split <;> omega))
  have ht : Poly (fun n => steps p false (u n)) :=
    (((Poly.const _).mul hu).add (Poly.const _)).add (Poly.const _)
  refine ⟨(s.users.polynomial.add ((hu.add (Poly.const 1)).add hp)).add ht,?_⟩
  simp only [space,costs]
  have three := Poly.const 3
  exact (s.users.space_poly (Poly.const 0)).add (((((((three.mul hu).add
    (three.mul hp)).add (Poly.const _)).add (Poly.const _)).add (Poly.const _)).add
    (Poly.const _)).add ((Poly.const 8).mul ht))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch.Indexed

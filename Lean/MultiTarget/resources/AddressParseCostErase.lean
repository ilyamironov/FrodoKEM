import AddressParseCostBound

/-! Removing the instrumentation commutes with parsing every input,
including truncation, failed bounds checks and trailing garbage. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}
namespace Paid

def forget {α : Type} (r : α × List Bool × ℕ) := (r.1,r.2.1)

variable (p : Profile) (w g : ℕ)

theorem next_erases (bs : List Bool) :
    (next p w g bs).map forget = Binary.next p w bs := by
  match bs with
  | false :: false :: _ | false :: true :: _ => rfl
  | true :: false :: r =>
    rw [next,Binary.next]
    cases readNat r with
    | none => rfl
    | some z =>
      rcases z with ⟨n,t⟩
      simp only [Option.bind_eq_bind,Option.bind_some,← recover_erases p w g]
      cases recover p w g (t.take n) <;> rfl
  | true :: true :: b :: r =>
    rw [next,Binary.next]
    cases readPin p r with
    | none => rfl
    | some z =>
      rcases z with ⟨j,t⟩
      cases h : readNat t with
      | none => simp [h]
      | some z =>
        rcases z with ⟨n,u⟩
        simp only [Option.bind_eq_bind,Option.bind_some,h]
        split <;> rfl
  | [] | [true] | [false] | [true,true] => rfl

theorem loop_erases (k : ℕ) (bs : List Bool) :
    (loop p w g k bs).map Prod.fst = Binary.loop p w k bs := by
  induction k generalizing bs with
  | zero => cases bs <;> rfl
  | succ k ih =>
    rw [loop,Binary.loop]
    split
    · rfl
    rw [← next_erases p w g]
    cases next p w g bs with
    | none => rfl
    | some z =>
      rcases z with ⟨a,r,c⟩
      simp only [Option.map_some,forget,Option.bind_eq_bind,Option.bind_some,← ih]
      cases loop p w g k r <;> rfl

theorem block_erases (bs : List Bool) :
    (readBlock p w g bs).map forget = Binary.readBlock p w bs := by
  unfold readBlock Binary.readBlock Binary.parse
  cases unpack bs with
  | none => rfl
  | some z =>
    rcases z with ⟨s,r⟩
    simp only [Option.bind_eq_bind,Option.bind_some,← loop_erases p w g]
    cases loop p w g s.length s <;> rfl

theorem probes_erases (k : ℕ) (bs : List Bool) :
    (readProbes p w g k bs).map forget = Binary.readProbes p w k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih =>
    rw [readProbes,Binary.readProbes]
    simp only [← block_erases p w g,← ih]
    cases readBlock p w g bs with
    | none => rfl
    | some z =>
      rcases z with ⟨a,r,ca⟩
      simp only [Option.map_some,forget,Option.bind_eq_bind,Option.bind_some]
      cases readBlock p w g r with
      | none => rfl
      | some z =>
        rcases z with ⟨b,s,cb⟩
        simp only [Option.map_some,forget,Option.bind_some]
        cases readBlock p w g s with
        | none => rfl
        | some z =>
          rcases z with ⟨c,t,cc⟩
          simp only [Option.map_some,forget,Option.bind_some]
          cases readProbes p w g k t <;> rfl

theorem erases (raw : List Bool) :
    (read p w g raw).map Prod.fst = Binary.read p w raw := by
  unfold read front Binary.read Binary.readPrefix
  cases readNat raw with
  | none => rfl
  | some z =>
    rcases z with ⟨n,r⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases readNat r with
    | none => rfl
    | some z =>
      rcases z with ⟨i,s⟩
      simp only [Option.bind_some]
      split
      · simp only [← block_erases p w g,← probes_erases p w g]
        cases readBlock p w g s with
        | none => rfl
        | some z =>
          rcases z with ⟨a,t,ca⟩
          simp only [Option.map_some,forget,Option.bind_some]
          cases readProbes p w g n t with
          | none => rfl
          | some z =>
            rcases z with ⟨b,u,cb⟩
            simp only [Option.map_some,forget,Option.bind_some]
            cases readBlock p w g u with
            | none => rfl
            | some z =>
              rcases z with ⟨c,v,cc⟩
              cases v <;> rfl
      · rfl

end Paid
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary

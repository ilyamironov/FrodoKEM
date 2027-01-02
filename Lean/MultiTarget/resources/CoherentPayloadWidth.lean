import CoherentPayloadDecode
import BitSparseCost

/-! The position need not be as wide as the full sweep. Each source
opcode consumes at most two records. A window of twice the number of
opcodes suffices even if a later tick is requested. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact QuantumSparseStorage.SlotGates
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7600
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c H n : ℕ}


theorem request_delta (A B : Pass) (i j t : ℕ) (user : Fin u) (ct : Cipher p) (z : PairTag p)
    (e : request (w:=w) A user ct z i = .inr (B,j,t)) : t ≤ 2 := by
  match i with
  | 0 => rw [request] at e; split at e <;> simp [ordinary] at e
  | 1 =>
    rw [request] at e
    split at e
    · cases A with
      | pre m | post m => cases m <;> cases e
      | _ => cases e
    · cases e
  | 2 => rw [request] at e; split at e <;> simp [ordinary] at e
  | 3 => rw [request] at e; split at e <;> simp [ordinary] at e
  | _+4 => rw [request] at e; cases e; exact le_rfl

theorem route_delta (A B : Pass) (i j t : ℕ) (z : PairTag p) (f : Bool) (cmd : Command p w u)
    (e : route A i z f cmd = .inr (B,j,t)) : t ≤ 2 := by
  cases cmd with
  | idle | challenge => rw [route] at e; cases e; decide
  | gate | expand => cases i <;> simp [route,ordinary] at e; omega
  | transform =>
    match i with
    | 0 | 1 => simp [route,ordinary] at e
    | 2 => rw [route] at e; cases A with
      | pre m | post m => cases m <;> cases e
      | _ => cases e
    | _+3 => rw [route] at e; cases e; decide
  | observe =>
    cases i
    · rw [route] at e; split at e <;> simp [ordinary] at e
    · rw [route] at e; cases e; decide
  | submit =>
    rw [route] at e; split at e
    · cases e; decide
    · exact request_delta _ _ _ _ _ _ _ _ e

variable [NeZero u] (V : View p u c)

theorem replay_valid (ops : List (Opcode p)) (s : Status p w u c) (A : Pass)
    (i d : ℕ) : Valid (d + 2*ops.length) (replay V ops s A i d) := by
  induction ops generalizing s A i d with
  | nil => intro v m h; cases h
  | cons op ops ih =>
    rcases s with ⟨r,s⟩|e
    · rw [replay]
      rcases eq : pulse A i op (key V op r s) with (_|v)|⟨B,j,t⟩
      · intro v m h; cases h
      · intro a m h
        simp only [emit,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.2,List.length_cons]
        cases v <;> simp only [Code.position] <;> omega
      · intro v m h
        have le := ih _ B j (d+t) _ _ h
        have ht := route_delta _ _ _ _ _ _ _ _ eq
        rw [List.length_cons]
        omega
    · intro v m h; cases h

theorem run_window (w : ℕ) (ops : List (Opcode p)) (A : Pass) (i : ℕ) (xs : List (Tag p)) :
    Valid (2*ops.length) (run V w ops A i xs) := by
  simpa only [run,zero_add] using replay_valid V ops (initial p w u c none xs) A i 0

theorem read_window (w : ℕ) (ops : List (Opcode p)) (A : Pass) (i : ℕ) (xs : List (Tag p))
    (e : 2*ops.length ≤ H) :
    decode H (encode H (run V w ops A i xs)) = run V w ops A i xs :=
  roundtrip (fun v d h => (run_window V w ops A i xs v d h).trans e)

theorem frame_bits (p : Profile) : frameWidth p = portWidth p + 8*p.seedSEBytes := by
  unfold frameWidth portWidth Figure5QuantumCPA.width
  ring

theorem varying {P : ℕ → Profile} {W U H : ℕ → ℕ}
    (hp : Poly fun i => portWidth (P i)) (hs : Poly fun i => 8*(P i).seedSEBytes)
    (hl : Poly fun i => latchWidth (P i)) (ha : Poly fun i => addressWidth (P i))
    (hf : Poly fun i => 8*(P i).secBytes) (hw : Poly W) (hu : Poly U) (hh : Poly H) :
    Poly (fun i => Fintype.card (Pin (P i) (W i) (U i) (H i))) := by
  simp only [pin_count,frame_bits]
  exact width_poly (hp.add hs) hl ha hf hw hu hh

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload

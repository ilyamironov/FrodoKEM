import BitShortRead
import BitShortMachine

/-! A uniform compact digest printer. One finite control works for all
keys and unary indices at a given profile, independently of the surplus
work width. The decoder knows the profile and that width. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def states (p : Profile) := 2*field p + 19

def uniform (p : Profile) :
    Uniform (X:=fun _ => Pub p) (fun _ => key) (fun _ => stream) where
  machine := AppendBits.machine (payload p)
  time n := n + keyWidth p + states p
  polynomial := (Poly.size.add (Poly.const _)).add (Poly.const _)
  generates n v := by
    have h := AppendBits.emits (payload p) (key v) n
    rw [key_length,payload_length] at h
    rw [show n + keyWidth p + states p = n + keyWidth p + 2*(field p+8) + 3 by
      unfold states; omega]
    exact h

theorem state_count (p : Profile) : (uniform p).machine.states = states p := by
  change (payload p).length+3 = _
  rw [payload_length,states]
  omega

theorem costs (p : Profile) (n : ℕ) :
    (uniform p).machine.states = 2*field p + 19 ∧
    (uniform p).time n = n + keyWidth p + (2*field p+19) ∧
    (uniform p).space n (keyWidth p) = 11*(n+keyWidth p)+9*(2*field p+19)+10 := by
  refine ⟨state_count p,rfl,?_⟩
  unfold Uniform.space Machine.space
  rw [state_count]
  change (states p+1) + 3*(n+keyWidth p+3+2*(n+keyWidth p+states p)) +
      (symbolWidth Bool+1)*(n+keyWidth p+states p) = _
  rw [symbolWidth,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide,states]
  omega

variable {p : Profile} (v : Pub p) (n w : ℕ)

def output := ((uniform p).machine.run n (key v) ((uniform p).time n)).output

theorem printed : output v n = stream v := ((uniform p).generates n v).2

theorem emitted :
    let bs := output v n
    bs.length = dataSize p ∧
    read p w bs = (some (program (digest v) w),dataSize p) ∧
    expanded p w bs = some (tokens (digest v) w) ∧
    script p w bs = some (parse (field p+w) (tokens (digest v) w)) := by
  rw [printed]
  exact ⟨stream_length v,roundtrip v w,expanded_eq v w,script_eq v w⟩

/-- Evaluate the reconstructed gates from the actual machine output.
A malformed block or failure to parse makes the conclusion false. -/
theorem checked (d : ℕ) (h : PrivateCoins.Tape p) (T : Table p) :
    let bs := output v n
    match (read p w bs).1 with
    | none => False
    | some gs =>
      prepared (Assembly.gate h T (block gs)) (initial p (field p+w+1)) =
        Loader.vector (view p (field p) w (privateCode p (h (.inl v)),initial p (w+1))) ∧
      gs.length = field p+8 ∧
      blockPhysical d gs ≤ field p + (2*localRate (portWidth p)+4) +
        2*queryWork d (Figure5LimitedEncoding.bits p)+1 := by
  rw [printed]
  dsimp only
  rw [roundtrip]
  exact ⟨(loaded (digest v) w h T).start,instructions v w,price v w d⟩

theorem concrete (gen : Frodo.KEM.Generator) (n : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    dataSize p = 77200 ∧
    (uniform p).machine.states = 275 ∧
    (uniform p).time n = n + 77203 ∧
    (uniform p).space n (keyWidth p) = 11*n + 848693 := by
  intro p
  have k : keyWidth p = 76928 := by
    unfold keyWidth Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl,show p.d = 15 by rfl]
  have f : field p = 128 := rfl
  obtain ⟨s,t,u⟩ := costs p n
  rw [dataSize,s,t,u,k,f]
  refine ⟨rfl,rfl,?_,?_⟩ <;> omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short

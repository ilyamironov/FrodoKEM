import BitShortRowsResources

/-! Concrete costs for the positive-size family. Control states add
across seven separate machines. The conservative space bound also
adds their individual bounds. Only the printer reads the packet. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def controls (p : Profile) (plus : Bool) (w : ℕ) :=
  (machine p plus).states + (widthGen p plus w).machine.states +
    (boundGen p plus).machine.states + (bitsGen p plus).machine.states +
    (instructionGen p plus 0).machine.states + (instructionGen p plus 1).machine.states +
    (instructionGen p plus 7).machine.states

private theorem room (m : Machine Bool) (n a t : ℕ) :
    m.space n a t = m.states + 10 + 3*n + 3*a + 8*t := by
  unfold Machine.space symbolWidth
  rw [Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

theorem print_space_eq (p : Profile) (plus : Bool) (w n a : ℕ) :
    printSpace p plus w n a =
      controls p plus w + 70 + 21*n + 3*a + 8*printTime p plus w n := by
  simp only [printSpace,Uniform.space,room,controls,printTime]
  omega

theorem concrete_succ (gen : Frodo.KEM.Generator) (w n a : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    dataSize p (users true n) = (n+1)*76928 + 272 ∧
    (machine p true).states = 77204 ∧
    steps p true n = 76930*(n+1) + 275 ∧
    controls p true w = 386559 + w ∧
    printTime p true w n = 231330*n + 232166 + w ∧
    printSpace p true w n a = 1850661*n + 2243957 + 9*w + 3*a := by
  intro p
  have k : keyWidth p = 76928 := by
    unfold keyWidth Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl,show p.d = 15 by rfl]
  have f : field p = 128 := rfl
  have hs : controls p true w = 386559+w := by
    rw [controls,state_count]
    simp only [widthGen,boundGen,bitsGen,instructionGen,meter,Affine.machine,Bool.toNat_true,k,f]
    omega
  have ht : printTime p true w n = 231330*n + 232166 + w := by
    simp only [printTime,steps,users,widthGen,boundGen,bitsGen,instructionGen,meter,Affine.time,
      Bool.toNat_true,k,f]
    omega
  have cs := concrete gen true n a
  refine ⟨cs.1,cs.2.1,cs.2.2.1,hs,ht,?_⟩
  rw [print_space_eq,hs,ht]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch

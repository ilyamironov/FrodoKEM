import WideLimits
import PackedShadowNumbers

/-! A lower bound in binary printer transitions for the standard
640 profile. It applies to every source and packet, even at size zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}


private theorem numeric (x y t : ℕ) (n : ℕ)
    (h : 815262 * (2*(x + (y + 2^(n+5)))) ≤ 10*t + 815262*7) :
    2^(n+5+17) < t := by
  rw [pow_add] at h
  rw [pow_add,pow_add]
  have pos : 0 < 2^n := pow_pos (by decide) _
  norm_num at h ⊢
  omega

variable (gen : KEM.Generator)
variable {U W C : ℕ → ℕ} (a : Source.Family (Shadow.standard .l640 gen) U W) (sz : Sizes U C)
  [LinearOrder (Derive (Shadow.standard .l640 gen))] [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

theorem printer640 (i : ℕ) (A : Oracle (Shadow.standard .l640 gen))
    (z : Wire.PublicData (Shadow.standard .l640 gen) (U i) (C i))
    (h : PrivateCoins.Tape (Shadow.standard .l640 gen)) :
    2^78161 < (binary a sz).output.time i := by
  have floor := printer_floor a sz i A z h
  have e : portWidth (Shadow.standard .l640 gen) = 407619 := congrArg (fun x => x.2.2.1) (Shadow.frodo640 gen)
  rw [Demand.Binary.stride,e,BitContract.privateCount,BitContract.privateRows] at floor
  let p := Shadow.standard .l640 gen
  have hn : p.n = 640 := rfl
  have hd : p.d = 15 := rfl
  have hf : p.secBytes = 16 := rfl
  have hs : p.saltBytes = 32 := rfl
  have key : 128 + 8*p.n*p.d = 76928 := by rw [hn,hd]
  have deriv : 8*p.secBytes + (8*p.secBytes + 8*p.saltBytes) = 512 := by rw [hf,hs]
  have body : (8*p.n+64)*p.d + (8*p.saltBytes + 8*p.secBytes) = 78139+5 := by
    rw [hn,hd,hf,hs]
  rw [key,deriv,body,show 23+2*407619+1 = 815262 by decide] at floor
  rw [show 78161 = 78139+5+17 by decide]
  exact numeric (2^76928) (2^512) ((binary a sz).output.time i) 78139 floor

theorem extra640 : 2*portWidth (Shadow.standard .l640 gen) + 3 = 815241 := by
  have e : portWidth (Shadow.standard .l640 gen) = 407619 := congrArg (fun x => x.2.2.1) (Shadow.frodo640 gen)
  rw [e]


end
end Frodo.Security.SeedOnly.UniformGate.Wide

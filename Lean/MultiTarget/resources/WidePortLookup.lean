import WidePortShared
import WidePortShadow

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 65000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q a b : ℕ}
open Simulation Assembly
variable {w k u c : ℕ}

/-- Bystanders of a single expansion lookup, including the unused seed
lane. No clean-state requirement is imposed on those bits. -/
abbrev Rest (p : Profile) (w k : ℕ) :=
  Switch.Lane p × Bits (bits p + p.secBytes*8) × Bits w × Register p k

abbrev Exposed (p : Profile) (w k : ℕ) :=
  QROM.Basis (Shared.Address p) (Rest p w k) (rowBits p)

abbrev baseWidth (p : Profile) := (keyBits p+rowBits p)+(bits p+p.secBytes*8)
def split (p : Profile) (w k : ℕ) :
    Register p (size p w k) ≃ Exposed p w k where
  toFun z :=
    let v := (concat (a:=baseWidth p+w) (b:=k)).symm z.2
    let s := (concat (a:=baseWidth p) (b:=w)).symm v.1
    let t := (concat (a:=keyBits p + rowBits p) (b:=bits p+p.secBytes*8)).symm s.1
    let o := (concat (a:=keyBits p) (b:=rowBits p)).symm t.1
    let x := (Switch.address p).symm o.1
    (x.1,o.2,x.2,t.2,s.2,z.1,v.2)
  invFun z :=
    let r := z.2.2
    let a := Switch.address p (z.1,r.1)
    (r.2.2.2.1,concat (concat (concat (concat (a,z.2.1),r.2.1),r.2.2.1),r.2.2.2.2))
  left_inv z := by simp
  right_inv z := by simp

def shared (p : Profile) (w k : ℕ) : Shared.Circuit p (Register p (size p w k)) :=
  .lookup (H:=Rest p w k) (b:=rowBits p) (split p w k) (publicCode p)
end
end Frodo.Security.SeedOnly.UniformGate.WidePort

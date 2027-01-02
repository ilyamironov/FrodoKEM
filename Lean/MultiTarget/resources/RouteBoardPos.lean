import RouteTypes
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/- The counter expressions use natural indices. The bounds proved against
   the actual compact embedding below justify every conversion to Fin. -/
def bankPos (p : Profile) (n user : ℕ) (b : Fin (p.secBytes*8)) :=
  portWidth p + n + (b.val + (p.secBytes*8)*user)

def scanStart (p : Profile) (u n : ℕ) :=
  let h := Figure5LimitedEncoding.bits p + p.secBytes*8
  (portWidth p+n) + ((u*(p.secBytes*8)+(h+h))+h)

def replyPos (p : Profile) (u n : ℕ) (b : Fin (rowBits p)) :=
  scanStart p u n + (keyBits p + b.val)

def flagPos (p : Profile) (u n slot : ℕ) :=
  scanStart p u n + ((keyBits p + rowBits p) + slot)

def payloadStart (p : Profile) (u q n : ℕ) :=
  let ports := u*(8*p.secBytes) + 3*(Figure5LimitedEncoding.bits p + 8*p.secBytes)
  (portWidth p+n) + (ports + ((keyBits p+rowBits p+(2*(q+q)+2))+(1+addressWidth p)))

def opPos (p : Profile) (u q n : ℕ) (b : Fin 20) := payloadStart p u q n + b.val

def userPos (p : Profile) (w u q n user : ℕ) :=
  payloadStart p u q n + (20+((4*q+1)+(3*(w+1)+(2*Source.frameWidth p+user))))

def latchPos (p : Profile) (w u q n : ℕ) (b : Source.Position p) :=
  userPos p w u q n (u + Rank.position b)

def detectorStart (p : Profile) (w u q n : ℕ) :=
  let ports := u*(8*p.secBytes) + 3*(Figure5LimitedEncoding.bits p + 8*p.secBytes)
  let len := Pulse.Payload.width (Source.frameWidth p) (Source.latchWidth p)
    (addressWidth p) (8*p.secBytes) w u (4*q)
  let hw := (keyBits p+rowBits p+(2*(q+q)+2)) +
    ((1+addressWidth p)+(len+(rowBits p+(portWidth p+(portWidth p+3)))))
  (portWidth p+n) + (ports+hw)

def slotPos (p : Profile) (w u q n slot : ℕ) (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes)) :=
  let idx := (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes) b).val +
    (1+(addressWidth p+(1+8*p.seedSEBytes)))*slot
  detectorStart p w u q n + (portWidth p + (Source.Translate.width p w + (1+(8*p.secBytes+idx))))

def pos (p : Profile) (w u q n slot : ℕ) : Tap p u → ℕ
  | .bank j b => bankPos p n j.val b
  | .reply b => replyPos p u n b
  | .op b => opPos p u q n b
  | .user j => userPos p w u q n j.val
  | .latch b => latchPos p w u q n b
  | .slot b => slotPos p w u q n slot b

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route

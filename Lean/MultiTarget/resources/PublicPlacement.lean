import FreeWidthIndexed
import PublicCompact
import PublicLowerScript
import MatScheduleCost
import PublicGen
import FreeScriptIndexed
import FreeBody
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)

namespace Compact.Placement

/-- A block of work wires with a specified output wire. -/
structure PortMap (A : Type) (bit : A → Bool) (n : ℕ) where
  put : A ↪ Bits n
  signal : Fin n
  read : ∀ x, put x signal = bit x

variable {A D : Type} {n d : ℕ} {bit : A → Bool}

def PortMap.left (b : PortMap A bit n) (c : D ↪ Bits d) :
    PortMap (D × A) (fun x => bit x.2) (d+n) :=
  ⟨pair c b.put,Fin.natAdd d b.signal,fun x =>
    (Physical.Suffix.high (c x.1) (b.put x.2) b.signal).trans (b.read x.2)⟩

def PortMap.move (b : PortMap A bit n) (c : D ≃ A) :
    PortMap D (fun x => bit (c x)) n :=
  ⟨c.toEmbedding.trans b.put,b.signal,fun x => b.read (c x)⟩

def PortMap.resize (b : PortMap A bit n) (h : n = d) : PortMap A bit d := h ▸ b

/-- Set the all-zero word to the prescribed start by XOR with a constant.
The physical header and final scratch wire are blank at each boundary. -/
def PortMap.embed (b : PortMap A bit n) (p : Profile) (x₀ : A) : A ↪ Register p (n+1) where
  toFun x := ((initial p (n+1)).1,concat ((fun i => xor (b.put x i) (b.put x₀ i)),fun _ : Fin 1 => false))
  inj' := by
    intro x y h
    have e := congrArg Prod.fst (concat.injective (congrArg Prod.snd h))
    apply b.put.injective
    funext i
    have eq := congrFun e i
    change xor (b.put x i) (b.put x₀ i) = xor (b.put y i) (b.put x₀ i) at eq
    cases k : b.put x₀ i <;> simpa [k] using eq

theorem PortMap.start (b : PortMap A bit n) (p : Profile) (x₀ : A) :
    initial p (n+1) = b.embed p x₀ x₀ := by
  refine Prod.ext rfl ?_
  funext i
  refine Fin.addCases (m:=n) (n:=1) (fun j => ?_) (fun j => ?_) i
  · change false = concat (_,_) (Fin.castAdd 1 j)
    rw [Physical.Suffix.low]
    simp
  · change false = concat (_,_) (Fin.natAdd n j)
    rw [Physical.Suffix.high]

theorem PortMap.output (b : PortMap A bit n) (p : Profile) (x₀ x : A) (h : bit x₀ = false) :
    (b.embed p x₀ x).2 (Fin.castAdd 1 b.signal) = bit x := by
  change concat (_,_) (Fin.castAdd 1 b.signal) = _
  rw [Physical.Suffix.low]
  simp [b.read,h]

def raw (n : ℕ) : Bits n ↪ Bits n := Function.Embedding.refl _

def bus (n : ℕ) : PortMap (Bits (n+1)) (fun z => z (Fin.last n)) (n+1) :=
  ⟨raw _,Fin.last n,fun _ => rfl⟩

def wires (e : A ≃ Fin n) : (A → Bool) ↪ Bits n :=
  (e.arrowCongr (Equiv.refl Bool)).toEmbedding

def bank (p : Profile) (u : ℕ) : Bank p u ↪ Bits (u * (p.secBytes*8)) :=
  ((Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))).toEmbedding

def port (p : Profile) : Port p ↪ Bits (Figure5LimitedEncoding.bits p+p.secBytes*8) :=
  pair (privateAddr p) (raw _)

def aux (p : Profile) (u : ℕ) :=
  pair (bank p u) (pair (port p) (port p))

def addr (a : ℕ) : (Val a → Bool) ↪ Bits (1+a) :=
  wires ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl (Fin a))).trans finSumFinEquiv)

/-- Match the order of the selector destination in Packed.Tick.Sweep.board. -/
def pins (p : Profile) (w u q : ℕ) : (Coherent.Pins.Code p w u q → Bool) ↪
    Bits (Pulse.Payload.width (Source.frameWidth p) (Source.latchWidth p) (addressWidth p)
      (8*p.secBytes) w u (4*q)) :=
  wires ((Rank.enum (Pulse.Payload.Pin p w u (4*q))).symm.trans
    (finCongr (Pulse.Payload.pin_count p w u (4*q))))

def scan (p : Profile) (m : ℕ) :=
  pair (pair (publicAddr p) (raw (rowBits p))) (raw m)

def tailMap (p : Profile) (s l : ℕ) : PortMap (Wide.Common.Space p s l)
    (fun x => (Wide.Common.view p s l x).2.2 (Fin.last _))
    (Wide.extra p + (portWidth p + ((portWidth p+s)+(l+1)))) :=
  (((bus ((portWidth p+s)+l)).left (portCode p)).left (raw (Wide.extra p))).move
    (Wide.Common.view p s l)

end Compact.Placement
end
end Frodo.Security.SeedOnly.UniformGate.Free

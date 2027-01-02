import PublicTransformComb
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Transform
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields reverseTag fields_dagger RawGate challenge Challenge)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Bennett (Bin gateCodes)
open Source.Adaptive.Readout.PackedDetector (A F)
open Assembler (literal)
variable {p : Profile} {w u c n : ℕ} {I J : Type}
variable (x : Input) {d : ℕ}
    {s v h y : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ}
local notation "In" => PacketBits x.p x.u x.c
local notation "Z" => missing x.p

/-! Indexed gate fields for each fixed formula and for the variable
number of joins. A join can cost a different number of gates from a leaf. -/

def flipRead (a : Counter In d s) :
    Indexed In d Z (fun i z r => [flip x.p (s i z r)]) :=
  Indexed.single a (Counter.const 0) (Counter.const 0) (Read.const (literal .flip))

def cxRead (a : Counter In d s) (b : Counter In d v) :
    Indexed In d Z (fun i z r => [cx x.p (s i z r) (v i z r)]) :=
  Indexed.single a b (Counter.const 0) (Read.const (literal .cx))

def ccxRead (a : Counter In d s) (b : Counter In d v) (c : Counter In d h) :
    Indexed In d Z (fun i z r => [ccx x.p (s i z r) (v i z r) (h i z r)]) :=
  Indexed.single a b c (Read.const (literal .ccx))

def joinRead (a : Counter In d s) (b : Counter In d v) (c : Counter In d h)
    (g : Bin) : Indexed In d Z (fun i z r => join x.p (s i z r) (v i z r) (h i z r) g) :=
  match g with
  | .and => ccxRead x a b c
  | .or => ((cxRead x a c).append (cxRead x b c)).append (ccxRead x a b c)
  | .eq => ((cxRead x a c).append (cxRead x b c)).append (flipRead x c)

def lastRead (k : Counter In d s) (f : Tree I) :
    Counter In d (fun i z r => f.last (s i z r)) :=
  k.add (Counter.const (f.nodes - 1))

def codeRead {src : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → I → ℕ}
    (get : ∀ a, Counter In d (fun i z r => src i z r a)) :
    (f : Tree I) → ∀ {k : ∀ i, Packet x.p (x.u i) (x.c i) → List ℕ → ℕ},
      Counter In d k →
      Indexed In d Z (fun i z r => code x.p (src i z r) f (k i z r))
  | .var a, _, pos => cxRead x (get a) pos
  | .bit false, _, _ => Indexed.nil
  | .bit true, _, pos => flipRead x pos
  | .join g l r, _, pos =>
    let a := lastRead x pos l
    let right := a.add (Counter.const 1)
    let b := lastRead x right r
    ((codeRead get l pos).append (codeRead get r right)).append
      (joinRead x a b (b.add (Counter.const 1)) g)

def mergeRead (m : Counter In d v) (n : ℕ) (k : Counter In d s) (idx : Counter In d h) :
    Indexed In d Z (fun i z r => mergeRow x.p (v i z r) n (s i z r) (h i z r)) :=
  let a := (k.add (idx.mul (Counter.const n))).add (Counter.const (n-1))
  let b := (k.add (m.mul (Counter.const (n+1)))).sub (idx.add (Counter.const 1))
  joinRead x a b (b.add (Counter.const 1)) .or

private theorem reverseRows (n : ℕ) (f : ℕ → I) :
    List.ofFn (fun j : Fin n => f (n-1-j.val)) =
      (List.ofFn (fun j : Fin n => f j.val)).reverse := by
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  simp only [List.length_ofFn]

def suffixRead (m : Counter In d v) (n : ℕ) (k : Counter In d s) :
    Indexed In d Z (fun i z r => suffixRows x.p (v i z r) n (s i z r)) :=
  (Indexed.loop m (mergeRead x (m.weakenBy 2) n (k.weakenBy 2)
    (Counter.reg ⟨0,by omega⟩))).congr (by
      intro i z r _
      exact congrArg List.flatten (reverseRows _ (mergeRow x.p (v i z r) n (s i z r))))

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen

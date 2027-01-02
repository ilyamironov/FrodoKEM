import WidePortTurnBox

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 90
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed Physical.Suffix
open Source.Translate (divide spill split)

def pairPins {A B : Type} {m n : ℕ} (a : Bits m ≃ A) (b : Bits n ≃ B) :
    Bits (m+n) ≃ A × B := concat.symm.trans (a.prodCongr b)
local infixr:50 " ⊗ₚ " => pairPins
def idPins (n : ℕ) := Equiv.refl (Bits n)

def prepare (p : Profile) (w q k : ℕ) :=
  let r := (1+(panel p (key p)+3)) + (Fintype.card (Blanks p (cap q) (key p)) + spare p w k)
  let h := idPins (keyBits p+rowBits p) ⊗ₚ idPins (addr p) ⊗ₚ idPins (f p)
  let extra := idPins (s p) ⊗ₚ idPins (s p) ⊗ₚ idPins 3
  let aux := (idPins (addr p) ⊗ₚ idPins (key p) ⊗ₚ extra) ⊗ₚ idPins r
  let tail := idPins 1 ⊗ₚ idPins (8*p.secBytes) ⊗ₚ idPins (tableWidth p (key p) (cap q)) ⊗ₚ
    idPins (2*q*entryWidth p w) ⊗ₚ aux
  let body := (idPins (s p) ⊗ₚ idPins (w+1)) ⊗ₚ (tail ⊗ₚ idPins 1)
  (h ⊗ₚ body) ⊗ₚ idPins (Wide.extra p)

def gather {H A F S V U R T L D B K Z E : Type} :
    ((H × A × F) × (S × V) × (U × R × T × L × (D × B) × K) × Z) × E ≃
      (A × (F × S) × B) × H × V × (U × R × T × L) × D × K × Z × E where
  toFun x :=
    let g := x.1.1
    let y := x.1.2.1
    let j := x.1.2.2.1
    let d := j.2.2.2.2
    ((g.2.1,(g.2.2,y.1),d.1.2),g.1,y.2,(j.1,j.2.1,j.2.2.1,j.2.2.2.1),d.1.1,d.2,x.1.2.2.2,x.2)
  invFun x :=
    let a := x.1
    let j := x.2.2.2.1
    let d := x.2.2.2.2
    (((x.2.1,a.1,a.2.1.1),((a.2.1.2,x.2.2.1),(j.1,j.2.1,j.2.2.1,j.2.2.2,(d.1,a.2.2),d.2.1),d.2.2.1)),d.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Spare (p : Profile) (w q k : ℕ) :=
  Bits (keyBits p + rowBits p) × Bits (w+1) ×
  (Bits 1 × Bits (8*p.secBytes) × Bits (tableWidth p (key p) (cap q)) × Bits (2*q*entryWidth p w)) ×
  Bits (addr p) × Bits ((1+(panel p (key p)+3)) + (Fintype.card (Blanks p (cap q) (key p)) + spare p w k)) ×
  Bits 1 × Bits (Wide.extra p)

abbrev N (p : Profile) (w q k : ℕ) := Wide.span p (Held.span p w q k)+1
def isolate (p : Profile) (w q k : ℕ) : Bits (N p w q k) ≃ Box p × Spare p w q k :=
  (prepare p w q k).trans gather

def circulate {X Y Z : Type} (e : X ≃ Y × Z) (r : Equiv.Perm Y) : Equiv.Perm X :=
  e.trans ((r.prodCongr (Equiv.refl _)).trans e.symm)

def network (p : Profile) (w q k : ℕ) : Equiv.Perm (Bits (N p w q k)) :=
  circulate (isolate p w q k) (route p)

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn

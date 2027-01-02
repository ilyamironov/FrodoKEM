import FreeReindex
import SynthQuery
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
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

/-- Circuits with a common sequence of oracle calls and controls
that depend on a spectator register. -/
inductive Family (p : Profile) (X I : Type) [Fintype I] : Type 1
  | const (a : Shared.Circuit p I)
  | localOp (u : X → Unitary I)
  | seq (a b : Family p X I)
  | inv (a : Family p X I)

namespace Family
variable {X : Type} [Fintype X]

def branch (x : X) : Family p X I → Shared.Circuit p I
  | .const a => a
  | .localOp u => .fixed (u x)
  | .seq a b => .seq (a.branch x) (b.branch x)
  | .inv a => .inverse (a.branch x)

def join : Family p X I → Shared.Circuit p (X × I)
  | .const a => a.reserve X
  | .localOp u => .fixed (act u)
  | .seq a b => .seq a.join b.join
  | .inv a => .inverse a.join

theorem unit (x : X) (f : X → Unitary I) : Along (Prod.mk x) (f x) (act f) := by
  intro s t eq i
  change f x (WithLp.toLp 2 fun j => t (x,j)) i = f x s i
  exact congrArg (fun v => f x v i) (by ext j; exact eq j)

theorem along (a : Family p X I) (x : X) (T : Table p) :
    Along (Prod.mk x) ((a.branch x).run T) (a.join.run T) := by
  induction a with
  | const a => exact spectator x a T
  | localOp u => exact unit x u
  | seq a b ha hb => exact ha.then_gate hb
  | inv a ha => exact SynthTransport.adjoint ha

theorem cost (a : Family p X I) (x : X) (q y : ℕ) :
    a.join.charge q y = (a.branch x).charge q y := by
  induction a with
  | const a => exact Shared.Circuit.reserve_charge _ _ _ _
  | localOp => rfl
  | seq a b ha hb => exact congrArg₂ Nat.add ha hb
  | inv a ha => exact ha

end Family

open SynthScan
open QuantumSparseStorage.SlotGates
variable {m a : ℕ} {X : Type} [Fintype X]
variable (s : I → Fin m → Seed p) (f : X → I → Fin m → Bits (rowBits p) → Bool)

def gather : List (Fin m) → Family p X (Work p m a I)
  | [] => .const (.fixed (LinearIsometryEquiv.refl ℂ _))
  | i::is =>
    let load := Shared.Circuit.fixed (p:=p)
      (invert (feed (a:=a) (m:=m) (fun x => s x i)) (feed_inv _))
    let flag := fun b => invert (mark (a:=a) (p:=p) i (fun x => f b x i)) (mark_inv _ _)
    .seq (gather is) (.seq (.const load) (.seq (.const (ask p m a I))
      (.seq (.localOp flag) (.seq (.const (ask p m a I)) (.const load)))))

theorem branch_gather (is : List (Fin m)) (x : X) :
    (gather (a:=a) s f is).branch x = SynthScan.gather s (f x) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [gather,Family.branch,ih]
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free

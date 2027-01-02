import StructPortRouteLive
import RouteEmbedCost
import MatHeaderProgram

/-! A second coherent control for the routed private hash. Compute the
    conjunction into the spare bit, execute the existing controlled port,
    and clear the conjunction, including when the data bit was set. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Bank
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open Physical.HeaderGate (Along concat_gate)
open Structural.Control StructPort
open private Structural.Control.mark_run from StructControlLocal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8500
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n : ℕ}

def ask (p : Profile) (i : Fin n) : List (Op p (n+2)) :=
  [.localGate (Structural.Control.mark i)] ++ askHash p (tmp n) ++ [.localGate (Structural.Control.mark i)]

variable (h : Tape p) (T : Table p)

private theorem hash_pull (i : Fin n) (r : PortT p) (x : Figure5QuantumCPA.Addr p)
    (y : Bits (p.secBytes*8)) (u : Bits n) (s : State (Register p n)) :
    gate h T (block (askHash p i)) s ((r,x,y),u) =
    s ((r,x,if u i then QROM.wordXor y (privateCode p (h x)) else y),u) := by
  have step := hash_ok h T i x r
    (if u i then QROM.wordXor y (privateCode p (h x)) else y) u s
  cases e : u i <;> simpa only [e, Bool.false_eq_true, ite_true, ite_false, QROM.wordXor_cancel] using step

private theorem hash_tag (e t : Bool) (r : PortT p) (x : Figure5QuantumCPA.Addr p)
    (y : Bits (p.secBytes*8)) (u : Bits n) (s : State (Register p (n+2))) :
    gate h T (block (askHash p (tmp n))) s (tag e t ((r,x,y),u)) =
    s (tag e t ((r,x,if t then QROM.wordXor y (privateCode p (h x)) else y),u)) := by
  have a := hash_pull h T (tmp n) r x y (tag e t ((r,x,y),u)).2 s
  rw [scratch] at a
  exact a

theorem ask_along (e : Bool) (i : Fin n) :
    Along (tag e false) (if e then gate h T (block (askHash p i)) else LinearIsometryEquiv.refl ℂ _)
      (gate h T (block (ask p i))) := by
  rintro s t agree ⟨⟨r,x,y⟩,u⟩
  rw [ask,concat_gate,concat_gate]
  change (Structural.Control.mark i).run
    (gate h T (block (askHash p (tmp n))) ((Structural.Control.mark i).run t))
    (tag e false ((r,x,y),u)) = _
  rw [Structural.Control.mark_run,hash_tag,Structural.Control.mark_run]
  cases e
  · simp [agree]
  · simp only [Bool.true_and,Bool.false_xor,Bool.xor_self,ite_true,agree]
    exact (hash_pull h T i r x y u s).symm

theorem ask_weighted (p : Profile) (i : Fin n) (v x : ℕ) :
    (block (ask p i)).weighted v x 0 = 2*v := by
  have loc : (block [(Op.localGate (Structural.Control.mark i) : Op p (n+2))]).weighted v x 0 = 0 := rfl
  rw [ask,Placement.cat_calls,Placement.cat_calls,loc,StructPort.hash_cost]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Bank

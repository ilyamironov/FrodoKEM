import LowMonitor
import LowSaveVerified

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire SHAKEMatrix
open Frodo.KEM (Profile)
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
abbrev Remaining := {r : Kind // r ≠ .saveReply}

variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)] (piece : Remaining → Engine a sz)
    (j : ℕ)

/-- The save sweep uses the actual control pins. The seven other operations
    use the computed enable bit, then erase it again. -/
def parts (r : Kind) : Engine a sz :=
  if h : r = .saveReply then engine a sz else wrap a sz r (piece ⟨r,h⟩)

def body := assemble a sz (parts a sz piece)

theorem checked (ok : ∀ r, ImplementsEnabled a sz r.val (piece r)) (k : Kind) :
    Verified a sz k (parts a sz piece k) := by
  unfold parts
  split
  · rename_i h
    subst k
    exact verified a sz
  · rename_i h
    exact wrap_ok a sz k _ (ok ⟨k,h⟩)

theorem executes (ok : ∀ r, ImplementsEnabled a sz r.val (piece r)) :
    Machine.ExecutesBody a sz (body a sz piece) :=
  executesBody a sz _ (checked a sz piece ok)

theorem corresponds (ok : ∀ r, ImplementsEnabled a sz r.val (piece r)) (base : Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a (fun _ : Unit => base) j (build a sz (body a sz piece) j) :=
  Machine.corresponds a sz _ j _ ((executes a sz piece ok).correct a sz _ j)

theorem costs (ell : ℕ → ℕ) (h : Poly fun n => 2^(ell n)) :
    (Poly fun n => 6516*(majorant a sz (body a sz piece) ell n)^7) ∧
    (Poly fun n => 1004*(majorant a sz (body a sz piece) ell n)^5) ∧
    ∀ n, fullTime a sz (body a sz piece) ell n ≤ 6516*(majorant a sz (body a sz piece) ell n)^7 ∧
      fullSpace a sz (body a sz piece) ell n ≤ 1004*(majorant a sz (body a sz piece) ell n)^5 :=
  polynomial a sz (parts a sz piece) ell h

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save

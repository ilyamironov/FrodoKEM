import WidePortLookup

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 70000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q a b : ℕ}
open Simulation Assembly
variable {w k u c : ℕ}
def showPort (r : Register p k) (x : Register p w) : Exposed p w k :=
  (x.1.1.1,x.1.1.2,fun _ => false,concat (privateAddr p x.1.2.1,x.1.2.2),x.2,r)

theorem exposed (r : Register p k) (x : Register p w) :
    (split p w k).symm (showPort r x) = encode r x := by
  change (r.1,concat (concat (concat (concat
    (Switch.address p (x.1.1.1,fun _ => false),x.1.1.2),
    concat (privateAddr p x.1.2.1,x.1.2.2)),x.2),r.2)) = _
  rw [Switch.canonical]; rfl

def expandOut (T : Table p) (x : Register p w) : Register p w :=
  (((x.1.1.1,QROM.wordXor x.1.1.2 (publicCode p (Shared.read T x.1.1.1))),x.1.2),x.2)

variable (r : Register p k) (x : Register p w) (h : Tape p) (T : Table p)
theorem shared_at (ψ : State (Register p (size p w k))) (a : Shared.Address p)
    (b : Bits (rowBits p)) (o : Rest p w k) :
    (shared p w k).run T ψ ((split p w k).symm (a,b,o)) =
    ψ ((split p w k).symm (a,QROM.wordXor b (publicCode p (Shared.read T a)),o)) := by
  rw [shared,Shared.Circuit.run]
  rw [Shared.query_apply]

theorem shared_action (ψ : State (Register p (size p w k))) :
    (shared p w k).run T ψ (encode r x) = ψ (encode r (expandOut T x)) := by
  rw [← exposed,← exposed,showPort,showPort,shared_at]
  rfl

theorem shared_along (s : State (Register p w)) (t : State (Register p (size p w k)))
    (agree : ∀ y, t (encode r y) = s y) :
    (shared p w k).run T t (encode r x) = gate h T (block [.shared]) s x := by
  rw [shared_action,agree]
  rfl

theorem shared_price (p : Profile) (w k : ℕ) :
    let e := shared p w k
    e.queries = 1 ∧ e.locals = 0 ∧
    2 * Switch.pattern.length * (8*p.seedSEBytes) + e.queries =
      6 * (8*p.seedSEBytes) + 1 := ⟨rfl,rfl,rfl⟩

end
end Frodo.Security.SeedOnly.UniformGate.WidePort

import FeedSweep
import StructExprLut
import QExtract

/-! One hit-prefix stage first recognizes an unblocked hit. After the
    controlled copy it records whether any hit has been seen. The reverse
    pass restores the zero on the next prefix wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open AddressWire.Install (Moves)
open StructExpr (Goes)
open private Feed.cc_step from FeedSweep
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def detect (p : Profile) {n : ℕ} (prev next hit : Fin (n+1)) :
    List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.cx hit next)), .legacy (.localGate (.ccx prev hit next))]

def advance (p : Profile) {n : ℕ} (prev next : Fin (n+1)) :
    List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.cx prev next))]

def erase (p : Profile) {n : ℕ} (prev next hit : Fin (n+1)) :
    List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.cx prev next)), .legacy (.localGate (.ccx prev hit next)),
    .legacy (.localGate (.cx hit next))]

variable {p : Profile} {n : ℕ}

private theorem local_moves (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (a : y.1 = x.1) (b : y.2.1 = x.2.1) {ops : List (Local (Header p) (n+1))}
    (g : Goes ops x.2.2 y.2.2) :
    Moves (Assembly.gate h T (AddressWire.run
      ((ops.map Op.localGate).map AddressWire.Instr.legacy))) x y := by
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [b]
    exact g x.2.1 ψ
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [a]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

theorem prefix_moves {prev next hit : Fin (n+1)}
    (lt : prev < next) (lt' : next < hit) (h : Tape p) (T : Table p)
    (x y z : AddressWire.Space p (n+1)) (clean : x.2.2 next = false)
    (by₀ : y.1 = x.1) (hy : y.2.1 = x.2.1) (bz : z.1 = x.1) (hz : z.2.1 = x.2.1)
    (ay : ∀ r, r ≠ next → y.2.2 r = x.2.2 r)
    (az : ∀ r, r ≠ next → z.2.2 r = x.2.2 r)
    (fy : y.2.2 next = Arithmetic.QExtract.firstFlag (x.2.2 prev) (x.2.2 hit))
    (fz : z.2.2 next = (y.2.2 next ^^ x.2.2 prev)) :
    Moves (Assembly.gate h T (AddressWire.run (detect p prev next hit))) x y ∧
    Moves (Assembly.gate h T (AddressWire.run (advance p prev next))) y z ∧
    Moves (Assembly.gate h T (AddressWire.run (erase p prev next hit))) z x := by
  have step := (StructExpr.copy (Header p) x.2.2 lt'.ne').cat
    (Feed.cc_step (Header p) _ ⟨lt.ne,lt'.ne',(lt.trans lt').ne⟩)
  have split : put (put x.2.2 next (x.2.2 hit)) next
      (put x.2.2 next (x.2.2 hit) prev && put x.2.2 next (x.2.2 hit) hit) = y.2.2 := by
    rw [other _ _ lt.ne, other _ _ lt'.ne']
    funext r
    by_cases e : r = next
    · subst r
      rw [put_here, put_here, clean, Bool.false_xor, fy]
      rfl
    rw [other _ _ e, other _ _ e, ay r e]
  rw [split] at step
  have add := StructExpr.copy (Header p) y.2.2 lt.ne
  have total : put y.2.2 next (y.2.2 prev) = z.2.2 := by
    funext r
    by_cases e : r = next
    · subst r
      rw [put_here, ay prev lt.ne, fz]
    rw [other _ _ e, ay r e, az r e]
  rw [total] at add
  exact ⟨local_moves h T x y by₀ hy step,
    local_moves h T y z (bz.trans by₀.symm) (hz.trans hy.symm) add,
    local_moves h T z x bz.symm hz.symm (step.cat add).rev⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread

import FeedSweep
import PresentZero
import StructExprLut
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open StructExpr (Goes)

variable {n m : ℕ} {addr : Fin m → Fin (n+1)} {flag : Fin (n+1)}

def atom (H : Type) (ctrl : Bool) (f t : Fin (n+1)) : Local H (n+1) :=
  if ctrl then .cx f t else .x t

def mask (p : Profile) (ctrl : Bool) (a : Fin m → Fin (n+1)) (f : Fin (n+1))
    (d : Bits m) : List (AddressWire.Instr p (n+1)) :=
  ((List.finRange m).filter d).map fun k => .legacy (.localGate (atom (Header p) ctrl f (a k)))

theorem mask_elementary (p : Profile) (ctrl : Bool) (off : ∀ k, flag ≠ addr k) (d : Bits m) :
    ∀ g ∈ mask p ctrl addr flag d, MarkGate.Elementary g := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  cases ctrl
  · trivial
  · exact off k

private theorem sweep (H : Type) [Fintype H] (inj : Function.Injective addr)
    (off : ∀ k, flag ≠ addr k) (ctrl : Bool) (is : List (Fin m)) (nd : is.Nodup)
    (x y : Word (n+1))
    (away : ∀ r, (∀ k ∈ is, r ≠ addr k) → y r = x r)
    (change : ∀ k ∈ is, y (addr k) = (x (addr k) ^^ (if ctrl then x flag else true))) :
    Goes (is.map (fun k => atom H ctrl flag (addr k))) x y := by
  induction is generalizing x with
  | nil =>
    rw [show y = x from funext fun r => away r (by simp)]
    exact fun _ _ => rfl
  | cons k l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have first : Goes [atom H ctrl flag (addr k)]
        x (put x (addr k) (if ctrl then x flag else true)) := by
      cases ctrl
      · exact StructExpr.flip H x (addr k)
      · exact StructExpr.copy H x (off k)
    refine first.cat (ih tail _ ?_ ?_)
    · intro r hr
      by_cases e : r = addr k
      · subst r; rw [put_here]; exact change k (by simp)
      rw [other _ _ e]
      exact away r (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro e hr)
    · intro j hj
      have hjk : addr j ≠ addr k := inj.ne (fun e => fresh (e ▸ hj))
      rw [other _ _ hjk,other _ _ (off k)]
      exact change j (List.mem_cons_of_mem k hj)

theorem mask_moves {p : Profile} (inj : Function.Injective addr)
    (off : ∀ k, flag ≠ addr k) (ctrl : Bool) (d : Bits m)
    (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (a : y.1 = x.1) (b : y.2.1 = x.2.1)
    (away : ∀ r, (∀ k, r ≠ addr k) → y.2.2 r = x.2.2 r)
    (change : ∀ k, y.2.2 (addr k) =
      (x.2.2 (addr k) ^^ (d k && (if ctrl then x.2.2 flag else true)))) :
    Moves (Assembly.gate h T (AddressWire.run (mask p ctrl addr flag d))) x y := by
  let is := (List.finRange m).filter d
  let ops := is.map (fun k => atom (Header p) ctrl flag (addr k))
  have coding : mask p ctrl addr flag d =
      (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    simp only [ops,is,mask,List.map_map,Function.comp_def]
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [b]
    refine sweep (Header p) inj off ctrl is ((List.nodup_finRange m).filter d)
      x.2.2 y.2.2 ?_ ?_ x.2.1 ψ
    · intro r hr
      by_cases e : ∃ k, r = addr k
      · obtain ⟨k,rfl⟩ := e
        have z : d k = false := by
          by_contra! hz
          exact hr k (List.mem_filter.mpr ⟨List.mem_finRange k,by simpa using hz⟩) rfl
        simp [change,z]
      exact away r (not_exists.mp e)
    · intro k hk
      simp [change,(List.mem_filter.mp hk).2]
  rw [coding]
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [a]
  exact step.along (AddressWire.legacy_ok _ h T x.1)


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present

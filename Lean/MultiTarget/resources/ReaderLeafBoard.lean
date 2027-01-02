import ReaderLeafWires
import DispatchAdaptiveBoard

/-! Embed the finite board of a fixed profile into the real work bank.
The record and table banks have variable width. The spare cells are
routed into scratch exactly as in boardWiring. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Routed.Joint Physical QuantumSparseStorage.SlotGates
open QuantumChallengeCell RewindAmplify SparseDB
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem slotRoute_val (p : Profile) (n m : ℕ) (le : n ≤ m)
    (i : Fin (tableWidth p (addressWidth p) n)) : (slotRoute p n m le i).val = i.val := by
  let e := tableIndex n (addressWidth p) (8*p.seedSEBytes)
  exact congrArg Fin.val (e.apply_symm_apply i)

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {W Q K : ℕ → ℕ}

def boardAddress (w : Counter input d (fun n _ _ => W n))
    (q : Counter input d (fun n _ _ => Q n))
    (s : Counter input d (fun n _ _ => rawWidth p (W n) (Q n) (K n)))
    (fit : ∀ n, room p ≤ K n) :
    Streaming.Address input d (fun n => (boardWiring (W n) (Q n) (K n) (fit n)).idx) := by
  let extra : Counter input d (fun n _ _ =>
      Physical.extra p (W n) (addressWidth p) (2*(Q n+Q n)+N p) (2*Q n) (K n)) :=
    (s.sub (((Counter.const (MatrixOracle.slots p)).add
      ((Counter.const (Translate.spill p)).add (w.add (Counter.const 1)))).add
      (Counter.const 1))).congr (by
        intro n _ _ _
        unfold rawWidth innerWidth Translate.width N
        omega)
  let table : Counter input d (fun n _ _ =>
      tableWidth p (addressWidth p) (2*(Q n+Q n)+N p)) :=
    ((((Counter.const 2).mul (q.add q)).add (Counter.const (N p))).add
      (Counter.const 2)).mul (Counter.const (1+(addressWidth p+(1+8*p.seedSEBytes))))
  let entry : Counter input d (fun n _ _ => entryWidth p (W n)) :=
    ((Counter.const (entryWidth p 0)).add w).congr (by
      intro n _ _ _
      unfold entryWidth
      omega)
  let labels := ((Counter.const 2).mul q).mul entry
  let work : RoutedAddress input d (fun n => workWire p (W n) (Q n)) :=
    Streaming.Address.fixed (fun _ => 0) (by intros;rfl)
  let rows : RoutedAddress input d (fun n => tableWire p (W n) (Q n)) :=
    Streaming.Address.fixed Fin.val (fun _ i => (slotRoute_val _ _ _ (by omega) i).symm)
  let records : RoutedAddress input d (fun n => recordsWire p (W n) (Q n)) :=
    ⟨fun i => (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim⟩
  let a := RoutedSpare.start (S:=fun n => Side p (W n) (Q n)) (I:=fun _ => Base p 0)
    (input:=input) (d:=d) (M:=K) (size p) 1 (span p+3) fit
  let b := a.prepend records labels
  let c := b.prepend rows table
  let g := c.prepend (sameAddress (fun _ _ => responseBits (p:=p))) (Counter.const _)
  let e := g.prepend (sameAddress (fun _ _ => nonzero (p:=p))) (Counter.const _)
  let f := e.append (sameAddress (fun _ _ _ (_ : Fin 1) => false)) extra
  let h := f.prepend (joinedAddress (sameAddress (fun _ _ => spillBits (p:=p))) work
    (Counter.const _)) ((Counter.const (Translate.spill p)).add (w.add (Counter.const 1)))
  let j := h.prepend (sameAddress (fun n (s : Side p (W n) (Q n)) _ => s.1)) (Counter.const _)
  exact ((j.take 1 (span p+3)).take (span p+3) 0).live

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed

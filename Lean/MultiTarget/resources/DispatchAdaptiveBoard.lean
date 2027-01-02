import DispatchAdaptiveTable
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Routed.Joint Physical.HeaderGate
open QuantumChallengeCell RewindAmplify SparseDB
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
variable {u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical QuantumSparseStorage.SlotGates

def room (p : Profile) [LinearOrder (Derive p)] := size p + 1 + (span p + 3)

abbrev Side (p : Profile) (w q : ℕ) :=
  Bank p × Bits (w+1) × Bits (2*q * entryWidth p w)

def spillBits (x : Base p 0) := (Translate.divide p (view p 0 x.2.1).1).2
def nonzero (x : Base p 0) : Bits 1 := fun _ => decide (x.1 ≠ Stage.blank p)
def responseBits (x : Base p 0) := offset (bytes _ (Stage.blank p)) (bytes _ x.1)
def emptyBits (x : Base p 0) := records (h:=0) (Stage.empty p 0) 0 x

def short (s : Side p w q) (x : Base p 0) : Bits (reserve (span p)) :=
  let bits := concat (concat (concat (s.1,concat (concat (spillBits x,x.2.1.2.2.2),
    concat (concat (nonzero x,concat (responseBits x,concat (tab (2*(0+0)+N p) x,
      concat (emptyBits x,fun _ : Fin (size p) => false)))),fun _ : Fin 1 => false))),
      fun _ : Fin 1 => false),fun _ : Fin (span p+3) => false)
  bits

def wide (k : ℕ) (s : Side p w q) (x : Base p 0) : Bits (rawWidth p w q k) :=
  let bits := concat (s.1,concat (concat (spillBits x,extra s.2.1 x.2.1.2.2.2),
    concat (concat (nonzero x,concat (responseBits x,concat (tab (2*(q+q)+N p) x,
      concat (s.2.2,fun _ : Fin k => false)))),fun _ : Fin 1 => false)))
  bits

theorem empty_count (f : Side p w q → Base p 0 → Bool) :
    count (fun (_ : Side p w q) => emptyBits) f = 0 := by
  unfold count
  exact Finset.sum_eq_zero (fun i _ => (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim)

theorem board_cover (w q k : ℕ) (hk : room p ≤ k) :
    Covers (short (p:=p) (w:=w) (q:=q)) (wide k) := by
  intro f
  have table :
      count (fun (_ : Side p w q) => tab (p:=p) (2*(0+0)+N p)) f ≤
        count (fun (_ : Side p w q) => tab (p:=p) (2*(q+q)+N p)) f ∧
      (¬ quiet f → count (fun (_ : Side p w q) => tab (p:=p) (2*(q+q)+N p)) f ≤
        count (fun (_ : Side p w q) => tab (p:=p) (2*(0+0)+N p)) f) := by
    rw [show 2*(0+0)+N p = N p by omega]
    exact table_count (p:=p) q f
  have work := extra_count f (fun x : Base p 0 => x.2.1.2.2.2) (fun s : Side p w q => s.2.1)
  unfold short wide
  simp only [sum_count,zero_count]
  have empty := empty_count f
  unfold room at hk
  constructor
  · split <;> omega
  intro nf
  have drop := quiet_count (fun s : Side p w q => s.2.2) f nf
  have hn : (fun _ _ => false) ≠ f := by rintro rfl; exact nf (fun _ _ _ => rfl)
  simp only [ite_eq_right hn]
  have := work.2 nf
  have := table.2 nf
  omega


def workWire (p : Profile) [LinearOrder (Derive p)] (w q : ℕ) :
    Wiring (fun (_ : Side p w q) (x : Base p 0) => x.2.1.2.2.2)
      (fun s x => extra s.2.1 x.2.1.2.2.2) where
  idx := ⟨fun _ => 0,fun i j _ => Fin.ext (by omega)⟩
  read s x j := by
    change extra s.2.1 x.2.1.2.2.2 0 = x.2.1.2.2.2 j
    simp [extra,show j = (0 : Fin (0+1)) from Fin.ext (by omega)]
  outside s x y i off := by
    have ne : i ≠ 0 := (off 0).symm
    simp [extra,ne]

def recordsWire (p : Profile) [LinearOrder (Derive p)] (w q : ℕ) :
    Wiring (fun (_ : Side p w q) => emptyBits (p:=p)) (fun s _ => s.2.2) where
  idx := ⟨fun i => False.elim (Nat.not_lt_zero i.val (by simpa using i.isLt)),
    fun i _ _ => (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim⟩
  read _ _ i := (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  outside _ _ _ _ _ := rfl

def slotRoute (p : Profile) (n m : ℕ) (le : n ≤ m) :
    Fin (tableWidth p (addressWidth p) n) ↪ Fin (tableWidth p (addressWidth p) m) :=
  let a := tableIndex n (addressWidth p) (8*p.seedSEBytes)
  let b := tableIndex m (addressWidth p) (8*p.seedSEBytes)
  let lift : TableWire p (addressWidth p) n ↪ TableWire p (addressWidth p) m :=
    ⟨fun j => (Fin.castLE (Nat.add_le_add_right le 2) j.1,j.2),
      fun _ _ e => Prod.ext (Fin.ext (congrArg (fun z => z.1.val) e)) (congrArg (fun z : TableWire p (addressWidth p) m => z.2) e)⟩
  (a.symm.toEmbedding.trans lift).trans b.toEmbedding

def tableWire (p : Profile) [LinearOrder (Derive p)] (w q : ℕ) :
    Wiring (fun (_ : Side p w q) => tab (p:=p) (2*(0+0)+N p))
      (fun _ => tab (p:=p) (2*(q+q)+N p)) where
  idx := slotRoute p _ _ (by omega)
  read _ x i := by
    simp only [tab,slotRoute,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    rfl
  outside s x y i off := by
    let a := tableIndex (2*(0+0)+N p) (addressWidth p) (8*p.seedSEBytes)
    let b := tableIndex (2*(q+q)+N p) (addressWidth p) (8*p.seedSEBytes)
    let j := b.symm i
    have ge : N p + 2 ≤ j.1.val := by
      by_contra! low
      let u : Fin (2*(0+0)+N p+2) := ⟨j.1.val, by omega⟩
      apply off (a (u,j.2))
      change b (Fin.castLE _ (a.symm (a (u,j.2))).1,(a.symm (a (u,j.2))).2) = i
      rw [Equiv.symm_apply_apply]
      exact b.apply_symm_apply i
    exact (line_empty x _ ge j.2).trans (line_empty y _ ge j.2).symm

/-- Address the fixed physical board by offsets in the concatenated
registers. The two temporary blocks of the local construction are placed
immediately after its original scratch block. -/
def boardWiring (w q k : ℕ) (hk : room p ≤ k) :
    Wiring (short (p:=p) (w:=w) (q:=q)) (wide k) := by
  let a := scratch (S:=Side p w q) (I:=Base p 0) (size p) 1 (span p+3) k hk
  let b := a.prepend (recordsWire p w q)
  let c := b.prepend (tableWire p w q)
  let d := c.prepend (Wiring.same (fun _ => responseBits (p:=p)))
  let e := d.prepend (Wiring.same (fun _ => nonzero (p:=p)))
  let f := e.append (Wiring.same (fun _ _ (_ : Fin 1) => false))
  let g := f.prepend ((Wiring.same (fun _ => spillBits (p:=p))).join (workWire p w q))
  let h := g.prepend (Wiring.same (fun s _ => s.1))
  exact (Spare.take (r:=span p+3) (t:=0) (Spare.take (r:=1) (t:=span p+3) h)).toWiring

theorem boardWire_eq (w q k : ℕ) (hk : room p ≤ k) (s : Side p w q) (x y : Base p 0) :
    Placement.put (boardWiring w q k hk).idx (wide k s x) (board s.1 y) =
      ((board s.1 y).1,wide k s y) := by
  refine Placement.put_eq _ _ _ _ rfl ?_ ((boardWiring w q k hk).outside s x y)
  intro j
  exact ((boardWiring w q k hk).read s y j).symm

theorem board_wire (w q k : ℕ) (hk : room p ≤ k) :
    ∃ e : Fin (reserve (span p)) ↪ Fin (rawWidth p w q k),
      ∀ (s : Side p w q) x y,
        Placement.put e (wide k s x) (board s.1 y) = ((board s.1 y).1,wide k s y) :=
  ⟨(boardWiring w q k hk).idx,boardWire_eq w q k hk⟩

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed

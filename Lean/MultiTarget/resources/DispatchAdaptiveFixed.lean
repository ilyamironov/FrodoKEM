import PulseLeaves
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

/-- The only operands left after fixing the two oracles are field elements.
The number of packet slots and the work tape length do not occur here. -/
inductive Atom (p : Profile)
  | expand | launch | digest | lanePre | lanePost | requestPre
  | swap (a b : Field p)
  deriving Fintype

def atom (h : Tape p) (T : Table p) (w : ℕ) : Atom p → Unitary (Physical.Base p w)
  | .expand => Branch.large _ (Ports.work ((shared p w).run T))
  | .launch => Branch.large _ (Ports.work (lane p w).prepare)
  | .digest => Branch.large _ (Ports.work (fixedQuery (QuantumMeasuredParallel.g1 (0 : Fin 1))
      (splitTape p h).1))
  | .lanePre => Branch.large _ (LinearIsometryEquiv.refl ℂ _)
  | .lanePost => Branch.large _
      ((Rewind.Frame.gRead (seedPort (splitTape p h).2.1
        (QuantumMeasuredParallel.g2 (0 : Fin 1)))).trans
        (Ports.work (fixedQuery (QuantumMeasuredParallel.finalHash (0 : Fin 1)) (splitTape p h).2.2)))
  | .requestPre => LinearIsometryEquiv.refl ℂ _
  | .swap a b => Branch.switch _ a b

theorem atom_exact (h : Tape p) (T : Table p) (w : ℕ) (x : Atom p) :
    Exact p (atom h T w x) := by
  cases x with
  | expand => exact Exact.act _ (fun _ => (Exact.expansion w T).work)
  | launch => exact Exact.act _ (fun _ => (Exact.id p (Wires p w)).work)
  | digest => exact Exact.act _ (fun _ => (Exact.fixed p _ _).work)
  | lanePre => exact Exact.act _ (fun _ => Exact.id p _)
  | lanePost =>
    exact Exact.act _ (fun _ => (Exact.g₂ w T (splitTape p h).2.1).trans
      (Exact.fixed p (QuantumMeasuredParallel.finalHash (W:=Aux p w) (0 : Fin 1))
        (splitTape p h).2.2).work)
  | requestPre => exact Exact.id p _
  | swap => exact Exact.perm p _

abbrev Bank (p : Profile) := Bits (MatrixOracle.slots p)

/-- One arm per operation and its live operands. In a derived response,
only the message from the derivation triple affects the selected table. -/
inductive BoardKey (p : Profile)
  | expand | launch | digest | lanePre | lanePost | requestPre
  | restore (z : Field p)
  | fallback (ct : Source.Cipher p) (fb : Field p)
  | derived (ct : Source.Cipher p) (pk : Pub p) (m : Field p)
  deriving Fintype

theorem boardKey_card (p : Profile) :
    Fintype.card (Option (BoardKey p)) = 7 + Fintype.card (Field p) +
      Fintype.card (Source.Cipher p) * Fintype.card (Field p) +
      Fintype.card (Source.Cipher p) * (Fintype.card (Pub p) * Fintype.card (Field p)) := by
  rw [Fintype.card_option]
  simp only [← Fintype.card_congr (BoardKey.proxyTypeEquiv p),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_unit,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  omega

/-- Only the operands of a reachable block select a member of the
fixed library. Its action can still depend on the entire oracle bank. -/
def evalKey (h : Tape p) : BoardKey p → Atom p
  | .expand => .expand
  | .launch => .launch
  | .digest => .digest
  | .lanePre => .lanePre
  | .lanePost => .lanePost
  | .requestPre => .requestPre
  | .restore z => .swap z (Stage.blank p)
  | .fallback ct fb =>
      let rs := splitTape p h
      .swap (Stage.blank p) (rs.2.2 (ct.1,ct.2,fb))
  | .derived ct pk m =>
      let rs := splitTape p h
      let secret := rs.2.1 (rs.1 pk,m,ct.2)
      .swap (Stage.blank p) (rs.2.2 (ct.1,ct.2,secret))

def action (F : BoardKey p) (d : Bank p) :=
  atom (Routed.Joint.env p d).1 (Routed.Joint.env p d).2 0 (evalKey (Routed.Joint.env p d).1 F)

def Small (p : Profile) [LinearOrder (Derive p)] (n : ℕ) :=
  ∀ F : BoardKey p, Together (D:=fun _ : Bank p => Physical.Base p 0) (action F) p n

theorem small (p : Profile) [LinearOrder (Derive p)] : ∃ n, Small p n := by
  have all (F : BoardKey p) : ∃ n, Together (D:=fun _ : Bank p => Physical.Base p 0)
      (action F) p n := allArms _ (fun d => atom_exact _ _ _ _)
  choose n ok using all
  let m := Finset.univ.sup n
  refine ⟨m,fun F => ?_⟩
  obtain ⟨f,gs,h⟩ := ok F
  have le : n F ≤ m := Finset.le_sup (f:=n) (Finset.mem_univ F)
  let idx : Fin (n F) ↪ Fin m :=
    ⟨Fin.castLE le,fun _ _ eq => Fin.ext (congrArg (@Fin.val m) eq)⟩
  exact ⟨f.trans (increase le),gs.map (Placement.wire idx),fun d =>
    Structural.Control.nest (f:=fun x => f ⟨d,x⟩) (g:=increase le)
      (h d) (widen idx (fun _ => false) gs)⟩

def size (p : Profile) [LinearOrder (Derive p)] := Classical.choose (small p)

abbrev span (p : Profile) [LinearOrder (Derive p)] := rawWidth p 0 0 (size p)

def cell (p : Profile) [LinearOrder (Derive p)] :
    (Σ _ : Bank p, Physical.Base p 0) ↪ Register p (span p) where
  toFun x := Fetch.view p _ (innerWidth p 0 0 (size p))
    (x.1,(baseLayout p 0 0 (size p) (n:=0) le_rfl).label x.2)
  inj' := by
    rintro ⟨d,i⟩ ⟨d',j⟩ h
    have he := (Fetch.view p _ (innerWidth p 0 0 (size p))).injective h
    have eq : d = d' := congrArg Prod.fst he
    subst d'
    exact congrArg (Sigma.mk d) (Routed.Joint.injective 0 0 (size p) (n:=0) le_rfl
      (congrArg Prod.snd he))

def board (d : Bank p) (x : Physical.Base p 0) := Detect.extend (cell p ⟨d,x⟩)

theorem board_ok (F : BoardKey p) : ∃ xs : Pad p (span p),
    ∀ d, Along (board d) (action F d) (Structural.Control.chain xs) :=
  Together.place _ (Classical.choose_spec (small p) F) (raw_le p 0 0 (size p)) (cell p)

def gates (F : BoardKey p) := Classical.choose (board_ok F)
def price (p : Profile) [LinearOrder (Derive p)] :=
  Finset.univ.sup fun F : BoardKey p => (gates F).length

theorem gates_ok (F : BoardKey p) (h : Tape p) (T : Table p) :
    let d := Fetch.saved (MatrixOracle.index p) h T
    Along (board d) (atom h T 0 (evalKey h F)) (Structural.Control.chain (gates F)) := by
  intro d
  have ok := Classical.choose_spec (board_ok F) d
  unfold action at ok
  rw [show Routed.Joint.env p d = (h,T) from saved_eq h T] at ok
  exact ok

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Fixed

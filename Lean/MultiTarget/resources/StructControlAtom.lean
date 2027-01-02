import StructControlCost
import StructAtom

/-! Uniform application on a register containing a coherent branch
label. No hypothesis about the amplitudes or record distribution. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}

open Source Source.Adaptive Source.Adaptive.Compact
open Physical.HeaderGate

open QuantumChallengeCell Assembly PrivateCoins
variable {J : Type} [Fintype J]

theorem along_act [Fintype I] [Fintype H] (e : J × I → H) (U : J → Unitary I)
    (V : Unitary H) (a : ∀ j, Along (fun x => e (j,x)) (U j) V) :
    Along e (act U) V := by
  rintro s t ht ⟨j,x⟩
  rw [act_apply]
  exact a j _ t (fun y => ht (j,y)) x

theorem basis [Fintype I] [Fintype H] (e : Layout (fun _ : I => 0) 0 H)
    {U : Unitary I} {V : Unitary H} (a : Along e.label U V) :
    BasisGate e U V := by
  intro x _
  rw [e.expand]
  exact a.column (fun _ _ => e.faithful _ _ (le_refl _) (le_refl _)) x

theorem atom [Fintype I] (e : Layout (fun _ : I => 0) 0 (Register p (n+1)))
    (h : Tape p) (T : Table p) {U : Unitary I} {xs : Routed.Ops p n}
    (a : Along e.label U (gate h T (block xs))) :
    Routed.Atom e h T (fun _ => True) (fun _ => True) U xs := by
  intro x _
  refine ⟨?_,fun _ _ => trivial⟩
  rw [e.single]
  exact basis e a x (le_refl _)

theorem place_distinct {v v' : Bits k} {x x' : Wires p w} (a : place v x = place v' x') :
    v = v' ∧ x = x' := by
  have eq := blank_inj (blank_inj (blank_inj (blank_inj (blank_inj a))))
  change route v x = route v' x' at eq
  have same : v = v' := by
    simp only [route,Suffix.append,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at eq
    exact eq.2.2
  exact ⟨same, route_injective p w v (by rw [eq,same])⟩

def joint (p : Profile) (w : ℕ) (v : J → Bits k) (inj : Function.Injective v) :
    Layout (fun _ : J × Wires p w => 0) 0 (Register p (Translate.width p w+k+9+1)) where
  label x := place (v x.1) x.2
  faithful := by
    rintro ⟨j,x⟩ ⟨l,y⟩ _ _ he
    obtain ⟨a,b⟩ := place_distinct he
    exact Prod.ext (inj a) b

variable (d : Bank p w u k) (h : Tape p) (T : Table p)
    (r : J → Cursors p w u) (v : J → Bits k) (inj : Function.Injective v)

def blockOps (op : Opcode p) : Routed.Ops p (Translate.width p w+k+9) :=
  (routed d op).map Op.localGate

def coherent (op : Opcode p) := act fun j => localPart (dispatch (r j) op)

theorem joint_ok (ready : ∀ j, Ready d (r j) (v j)) (op : Opcode p) :
    Along (joint p w v inj).label (coherent r op) (gate h T (block (blockOps d op))) := by
  refine along_act _ _ _ ?_
  intro j s t eq x
  rw [blockOps,block_eq]
  exact routed_ok d h T (ready j) op s t eq x

theorem routed_atom (ready : ∀ j, Ready d (r j) (v j)) (op : Opcode p) :
    Routed.Atom (joint p w v inj) h T (fun _ => True) (fun _ => True) (coherent r op)
      (blockOps d op) :=
  atom _ _ _ (joint_ok d h T r v inj ready op)

theorem routed_state (ready : ∀ j, Ready d (r j) (v j)) (op : Opcode p)
    (s : State (J × Wires p w)) :
    gate h T (block (blockOps d op)) ((joint p w v inj).pack s) =
      (joint p w v inj).pack (coherent r op s) :=
  ((routed_atom d h T r v inj ready op).apply _ _ _ _ (fun _ _ => trivial)).1

/-- An explicit coherent register can contain live cursors, a pending
reply and any extra bits. All three can be recovered from the bank. -/
abbrev Branch (p : Profile) (w u n : ℕ) := Cursors p w u × Reply p × Bits n

def encodeBranch (b : Branch p w u n) := contents b.1 b.2.1 b.2.2

theorem branch_injective [NeZero u] :
    Function.Injective (encodeBranch (p:=p) (u:=u) (w:=w) (n:=n)) := by
  rintro ⟨a,y,z⟩ ⟨b,t,s⟩ he
  change contents a y z = contents b t s at he
  have pins (q : Pin p w u) : drivePin (bits a) y q = drivePin (bits b) t q := by
    have x := congrFun he ((standard p w u n).pin (q,false))
    rw [contents_pin,contents_pin] at x
    simpa only [inputs,Bool.xor_false] using x
  have curs : bits a = bits b := funext fun i => pins (.live i)
  have recov := congrArg Source.Adaptive.recover curs
  rw [recover_ok,recover_ok] at recov
  have tags : y = t := Prod.ext (pins .measured) (funext fun i => pins (.answer i))
  simp only [contents,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at he
  exact Prod.ext recov (Prod.ext tags he.2.2)

theorem standard_atom [NeZero u] (f : J → Branch p w u n) (fi : Function.Injective f)
    (op : Opcode p) :
    Routed.Atom (joint p w (encodeBranch ∘ f) (branch_injective.comp fi))
      h T (fun _ => True) (fun _ => True)
      (coherent (fun j => (f j).1) op) (blockOps (standard p w u n) op) :=
  routed_atom (standard p w u n) h T (fun j => (f j).1)
    (encodeBranch ∘ f) (branch_injective.comp fi)
    (fun j => standard_ready (f j).1 (f j).2.1 (f j).2.2) op

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control

import RouteRename
import RouteExactCore

/-! Move every exact block to a chosen register and restore the designated
wire encoding afterwards. Composed blocks share the comparison scratch. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def front (n k : ℕ) : Fin n ↪ Fin (n+k) :=
  ⟨Fin.castAdd k,by intro i j e; exact Fin.ext (congrArg (@Fin.val (n+k)) e)⟩

theorem widen (f : Fin n ↪ Fin w) (r : Bits w) (gs : List (Local (Header p) n)) :
    Along (Placement.put f r) (exec gs) (exec (gs.map (Placement.wire f))) := by
  induction gs with
  | nil => exact fun _ _ h => h
  | cons g gs ih => exact (Placement.wire_along f r g).then_gate ih

theorem append_eq (r : Bits k) :
    (Physical.Suffix.append (A:=Header p) (n:=n) r) =
      Placement.put (front n k) (concat ((fun _ => false),r)) := by
  funext x
  symm
  refine Placement.put_eq _ _ _ _ ?_ ?_ ?_
  · rfl
  · intro i; exact (Physical.Suffix.low x.2 r i).symm
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i h;exact (h i rfl).elim
    · intro i _;simp only [Physical.Suffix.append,Physical.Suffix.high]

theorem append_along (r : Bits k) (gs : List (Local (Header p) n)) :
    Along (Physical.Suffix.append r) (exec gs) (exec (gs.map (Placement.wire (front n k)))) := by
  rw [append_eq]
  exact widen _ _ _

def extEmb (p : Profile) (n : ℕ) : Register p n ↪ Register p (reserve n) :=
  ⟨extend,extend_injective p n⟩

theorem ext_along (gs : List (Local (Header p) n)) :
    ∃ vs : Pad p n, Along (extEmb p n) (exec gs) (exec vs) := by
  have a := append_along (fun _ : Fin 1 => false) gs
  have b := append_along (fun _ : Fin (n+3) => false) (gs.map (Placement.wire (front n 1)))
  exact ⟨_,nest (f:=Physical.Suffix.append (fun _ : Fin 1 => false))
    (g:=Physical.Suffix.append (fun _ : Fin (n+3) => false)) a b⟩

def digits (I : Type) [Fintype I] : I ↪ Bits (Fintype.card I) where
  toFun x j := decide (Fintype.equivFin I x = j)
  inj' := by
    intro i j h
    have s := congrFun h (Fintype.equivFin I j)
    simpa using s

def enum (p : Profile) (I : Type) [Fintype I] : I ↪ Register p (Fintype.card I) :=
  ⟨fun i => ((initial p 0).1,digits I i),fun _ _ h => (digits I).injective (congrArg Prod.snd h)⟩

def increase (le : n ≤ w) : Register p n ↪ Register p w :=
  let f : Fin n ↪ Fin w := ⟨Fin.castLE le,fun _ _ e => Fin.ext (congrArg (@Fin.val w) e)⟩
  ⟨Placement.put f (fun _ => false),Placement.put_injective _ _⟩

def Realizes (p : Profile) (n : ℕ) (U : Unitary I) :=
  ∃ E : I ↪ Register p n, ∃ xs : List (Local (Header p) n), Along E U (exec xs)

theorem Realizes.onBoard {U : Unitary I} (hn : Realizes p n U)
    (le : n ≤ w) (e : I ↪ Register p w) :
    ∃ ys : Pad p w, Along (e.trans (extEmb p w)) U (exec ys) := by
  obtain ⟨f,xs,hx⟩ := hn
  let g := f.trans (increase (p:=p) le)
  let idx : Fin n ↪ Fin w := ⟨Fin.castLE le,fun _ _ a => Fin.ext (congrArg (@Fin.val w) a)⟩
  let zs := xs.map (Placement.wire idx)
  have stage : Along g U (exec zs) :=
    nest (f:=f) (g:=increase le) hx (widen idx (fun _ => false) xs)
  obtain ⟨m,hm⟩ := ext_along zs
  obtain ⟨a,_,ha⟩ := renameAll e g
  obtain ⟨b,_,hb⟩ := renameAll g e
  refine ⟨a ++ m ++ b,?_⟩
  intro s t h i
  rw [chain_cat,chain_cat,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply]
  exact (hb _ i).trans (nest (f:=g) (g:=extEmb p w) stage hm s (exec a t)
    (fun j => (ha _ j).trans (h j)) i)

theorem Exact.trans {U V : Unitary I} (a : Exact p U) (b : Exact p V) : Exact p (U.trans V) := by
  obtain ⟨n,e,g,h⟩ := a
  obtain ⟨w,f,t,l⟩ := b
  let z := e.trans (increase (Nat.le_max_left n w))
  obtain ⟨r,hr⟩ := Realizes.onBoard (p:=p) (U:=U) ⟨e,g,h⟩ (Nat.le_max_left n w) z
  obtain ⟨s,hs⟩ := Realizes.onBoard (p:=p) (U:=V) ⟨f,t,l⟩ (Nat.le_max_right n w) z
  exact ⟨_,_,r ++ s,by rw [chain_cat];exact hr.then_gate hs⟩

theorem Exact.id (p : Profile) (I : Type) [Fintype I] :
    Exact p (LinearIsometryEquiv.refl ℂ (State I)) :=
  ⟨_,enum p I,[],fun _ _ h => h⟩

theorem Exact.perm (p : Profile) (e : Equiv.Perm I) :
    Exact p (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e) := by
  let f := enum p I
  obtain ⟨a,_,h⟩ := renameAll f (e.toEmbedding.trans f)
  refine ⟨_,f.trans (extEmb p _),a,?_⟩
  intro s t ha x
  obtain ⟨i,rfl⟩ := e.surjective x
  change _ = s (e.symm (e i))
  rw [Equiv.symm_apply_apply]
  exact (h t i).trans (ha i)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint

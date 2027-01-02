import AddressWireAdjoint
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

/-! Dynamic refinement. A logical private query has a typed address.
The raw Horner implementation needs agreement only on the support
of the incoming state. No restriction is imposed on inactive branches
or on the addresses between a load and its final bit transfer. -/

def Valid (x : Space p w) : Prop :=
  x.2.1.2.1 = blank p ∧ ∃ s, x.1.2 = privateAddr p s

def Supported (ψ : State (Space p w)) : Prop := ∀ z, ψ z ≠ 0 → Valid z

theorem logical_at (h : Tape p) (T : Table p) (ψ : State (Space p w))
    (m : Bus p) (u : PortT p) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) (r : Bits w) :
    gate h T (privateHash p w) ψ (m,(u,a,b),r) =
      ψ (m,(u,a,QROM.wordXor b (privateCode p (h (Equiv.swap (blank p) (decodePrivate p m.2) a)))),r) := by
  have e := Program.xor_apply (privateView p w) (privateCode p) h ψ
    (Equiv.swap (blank p) (decodePrivate p m.2) a) b (m,u,r)
  simp only [privateView,Equiv.coe_fn_symm_mk,Equiv.swap_apply_self] at e
  exact e

variable (c : Coins p q) (T : Table p)

def Safe (ψ : State (Space p w)) : List (Instr p w) → Prop
  | [] => True
  | g::gs => (g = .queryH → Supported ψ) ∧
      Safe (gate (PrivateCoins.eval c) T g.lower ψ) gs

theorem physical_eq (g : Instr p w) (ψ : State (Space p w))
    (valid : g = .queryH → Supported ψ) :
    (physical c g).run T ψ = gate (PrivateCoins.eval c) T g.lower ψ := by
  cases g with
  | queryH =>
    ext ⟨⟨x,y⟩,⟨u,a,b⟩,r⟩
    by_cases ok : a = blank p ∧ ∃ s, y = privateAddr p s
    · obtain ⟨rfl,s,rfl⟩ := ok
      exact private_match c T ψ _ _ _ _ _
    · have zero (t : Bits (p.secBytes*8)) : ψ ((x,y),(u,a,t),r) = 0 :=
        by_contra fun hn => ok (valid rfl _ hn)
      rw [Instr.lower,logical_at]
      exact (zero _).trans (zero _).symm
  | _ => rfl

theorem compile_ok (xs : List (Instr p w)) (ψ : State (Space p w)) (safe : Safe c T ψ xs) :
    (compile c xs).run T ψ = gate (PrivateCoins.eval c) T (run xs) ψ := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [Safe] at safe
    rw [compile,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,physical_eq c T g ψ safe.1]
    exact ih _ safe.2

theorem safe_append (xs ys : List (Instr p w)) (ψ : State (Space p w)) :
    Safe c T ψ (xs ++ ys) ↔ Safe c T ψ xs ∧
      Safe c T (gate (PrivateCoins.eval c) T (run xs) ψ) ys := by
  induction xs generalizing ψ with
  | nil => exact ⟨fun e => ⟨trivial,e⟩,fun h => h.2⟩
  | cons g xs ih =>
    rw [List.cons_append,Safe,ih,Safe,and_assoc]
    rfl

theorem safe_no_hash (xs : List (Instr p w)) (ψ : State (Space p w))
    (h : Instr.queryH ∉ xs) : Safe c T ψ xs := by
  induction xs generalizing ψ with
  | nil => trivial
  | cons g gs ih =>
    rw [Safe]
    exact ⟨fun he => (h (List.mem_cons.mpr (.inl he.symm))).elim,
      ih _ (fun e => h (List.mem_cons_of_mem _ e))⟩

theorem invokeH_safe (src : Fin (bits p) → Fin w) (ψ : State (Space p w))
    (ok : ∀ z, ψ z ≠ 0 → z.2.1.2.1 = blank p ∧
      ∃ s, QROM.wordXor z.1.2 (z.2.2 ∘ src) = privateAddr p s) :
    Safe c T ψ (invokeH src) := by
  have notin : Instr.queryH ∉ routeH (p:=p) src := by simp [routeH,transfers]
  rw [invokeH,safe_append,safe_append]
  refine ⟨⟨safe_no_hash c T _ _ notin,?_⟩,safe_no_hash c T _ _ notin⟩
  rw [Safe,Safe]
  refine ⟨fun _ => ?_,trivial⟩
  rintro ⟨⟨x,y⟩,u,r⟩ hn
  rw [routeH_at] at hn
  obtain ⟨hz,s,hs⟩ := ok _ hn
  change QROM.wordXor (QROM.wordXor y (r ∘ src)) (r ∘ src) = _ at hs
  rw [QROM.wordXor_cancel] at hs
  exact ⟨hz,s,hs⟩

theorem physical_adjoint (g : Instr p w) :
    (physical c g.dagger).run T = ((physical c g).run T).symm := by
  cases g with
  | queryH =>
    change rawHash c = (rawHash (w:=w) c).symm
    simp only [rawHash,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | legacy a => exact (Instr.legacy a).dagger_run (PrivateCoins.eval c) T
  | write i j => exact (Instr.write i j).dagger_run (PrivateCoins.eval c) T
  | read j i => exact (Instr.read j i).dagger_run (PrivateCoins.eval c) T
  | queryT => exact (Instr.queryT (p:=p) (w:=w)).dagger_run (PrivateCoins.eval c) T

theorem compile_adjoint (xs : List (Instr p w)) :
    (compile c (dagger xs)).run T = ((compile c xs).run T).symm := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    rw [dagger,List.reverse_cons,List.map_append,List.map_singleton,compile_append]
    change ((compile c (dagger gs)).run T).trans
      (((physical c g.dagger).run T).trans (LinearIsometryEquiv.refl ℂ _)) =
        (((physical c g).run T).trans ((compile c gs).run T)).symm
    rw [ih,physical_adjoint,LinearIsometryEquiv.symm_trans]
    ext v i
    rfl

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

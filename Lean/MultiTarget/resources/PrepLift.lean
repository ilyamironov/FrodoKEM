import PrivateProgram

/-! Adding idle registers changes the layout of the query's non-address
wires. It preserves the circuit, including the costs of adjoints. -/
namespace Frodo.Security
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell
open private Flag.liftGate from SecurityProofs.Quantum.RewindFlag
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I R X : Type} [Fintype I] [Fintype R] {w : ℕ}

namespace Shared.Circuit

variable (Y : Type) [Fintype Y]

def layout (e : I ≃ QROM.Basis X R w) : Y × I ≃ QROM.Basis X (Y × R) w where
  toFun x := ((e x.2).1, (e x.2).2.1, x.1, (e x.2).2.2)
  invFun v := (v.2.2.1, e.symm (v.1,v.2.1,v.2.2.2))
  left_inv x := by simp
  right_inv v := by simp

private theorem idle_query (e : I ≃ QROM.Basis (Address p) R w)
    (code : Answer p ↪ QROM.Word w) (T : Table p) :
    query (layout Y e) code T = act (fun _ : Y => query e code T) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨y,i⟩
  obtain ⟨⟨a,b,r⟩,rfl⟩ := e.symm.surjective i
  rw [act_apply, query_apply]
  exact query_apply (layout Y e) code T ψ a b (y,r)

def reserve : Circuit p I → Circuit p (Y × I)
  | .fixed U => .fixed (act fun _ => U)
  | @Circuit.lookup _ _ _ R _ w e code => .lookup (H:=Y × R) (b:=w) (layout Y e) code
  | .seq a b => .seq (reserve a) (reserve b)
  | .inverse a => .inverse (reserve a)

theorem reserve_run (a : Circuit p I) (T : Table p) :
    (a.reserve Y).run T = act (fun _ : Y => a.run T) := by
  induction a with
  | fixed => rfl
  | lookup e code => exact idle_query Y e code T
  | seq a b ha hb =>
    rw [reserve,run,ha,hb,run]
    apply LinearIsometryEquiv.ext
    intro ψ
    ext ⟨y,i⟩
    rfl
  | inverse a ha =>
    rw [reserve,run,ha,run]
    rfl

theorem reserve_flag (J : Type) [Fintype J] (a : Circuit p I) (T : Table p) :
    (a.reserve (Option J)).run T = Flag.liftGate (J:=J) (a.run T) := by
  rw [reserve_run]
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨y,i⟩
  rfl

theorem reserve_charge (a : Circuit p I) (x y : ℕ) :
    (a.reserve Y).charge x y = a.charge x y := by
  induction a with
  | fixed | lookup => rfl
  | seq a b ha hb => rw [reserve,charge,charge,ha,hb]
  | inverse a ha => exact ha

theorem reserve_queries (a : Circuit p I) : (a.reserve Y).queries = a.queries :=
  reserve_charge _ _ _ _

theorem reserve_locals (a : Circuit p I) : (a.reserve Y).locals = a.locals :=
  reserve_charge _ _ _ _

end Shared.Circuit

namespace SeedOnly.PrivateCoins.Program

variable (Y : Type) [Fintype Y]

theorem xor_apply (e : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R w)
    (code : Field p ↪ QROM.Word w) (h : Tape p) (ψ : State I)
    (a : Figure5QuantumCPA.Addr p) (b : QROM.Word w) (r : R) :
    xorGate e code h ψ (e.symm (a,b,r)) = ψ (e.symm (a,QROM.wordXor b (code (h a)),r)) := by
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : D (xorGate e code h ψ) =
      GHSFrodo.Reprogram.controlled (fun _ _ v => code v) h (D ψ) := by
    simp only [D, xorGate, GHS25.Selector.Multiplex.relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun v : State (QROM.Basis (Figure5QuantumCPA.Addr p) R w) => v (a,b,r)) eq

private theorem idle_lookup (e : I ≃ QROM.Basis (Figure5QuantumCPA.Addr p) R w)
    (code : Field p ↪ QROM.Word w) (h : Tape p) :
    xorGate (Shared.Circuit.layout Y e) code h = act (fun _ : Y => xorGate e code h) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext ⟨y,i⟩
  obtain ⟨⟨a,b,r⟩,rfl⟩ := e.symm.surjective i
  rw [act_apply,xor_apply]
  exact xor_apply (Shared.Circuit.layout Y e) code h ψ a b (y,r)

def reserve : Program p I → Program p (Y × I)
  | .block a => .block (a.reserve Y)
  | @Program.lookup _ _ _ R _ w e code => .lookup (R:=Y × R) (w:=w) (Shared.Circuit.layout Y e) code
  | .seq a b => .seq (reserve a) (reserve b)
  | .inverse a => .inverse (reserve a)

theorem lower_reserve (a : Program p I) (h : Tape p) :
    (a.reserve Y).lower h = (a.lower h).reserve Y := by
  induction a with
  | block => rfl
  | lookup e code =>
    rw [reserve,lower,lower,Shared.Circuit.reserve,idle_lookup]
  | seq a b ha hb => rw [reserve,lower,lower,ha,hb,Shared.Circuit.reserve]
  | inverse a ha => rw [reserve,lower,lower,ha,Shared.Circuit.reserve]

theorem reserve_run (a : Program p I) (h : Tape p) (T : Table p) :
    ((a.reserve Y).lower h).run T = act (fun _ : Y => (a.lower h).run T) := by
  rw [lower_reserve,Shared.Circuit.reserve_run]

theorem reserve_flag (J : Type) [Fintype J] (a : Program p I) (h : Tape p) (T : Table p) :
    ((a.reserve (Option J)).lower h).run T = Flag.liftGate (J:=J) ((a.lower h).run T) := by
  rw [lower_reserve,Shared.Circuit.reserve_flag]

theorem reserve_queries (a : Program p I) (h : Tape p) :
    ((a.reserve Y).lower h).queries = (a.lower h).queries := by
  rw [lower_reserve,Shared.Circuit.reserve_queries]

theorem reserve_locals (a : Program p I) (h : Tape p) :
    ((a.reserve Y).lower h).locals = (a.lower h).locals := by
  rw [lower_reserve,Shared.Circuit.reserve_locals]

theorem reserve_calls (a : Program p I) : (a.reserve Y).calls = a.calls := by
  induction a with
  | block | lookup => rfl
  | seq a b ha hb => rw [reserve,calls,calls,ha,hb]
  | inverse a ha => exact ha

end SeedOnly.PrivateCoins.Program
end
end Frodo.Security

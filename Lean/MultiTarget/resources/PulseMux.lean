import PulseSwitch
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
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}

/-! A pass visits each code once. The branch indexed by the current
record prefix is the only one to change its row. -/
variable (test : C → Pad p n) (body : C → List (Local (Header p) n))
def circuit (cs : List C) := cs.flatMap fun c => guarded (test c) (body c)

theorem length (cs : List C) {a b : ℕ} (ht : ∀ c, (test c).length ≤ a)
    (hb : ∀ c, (body c).length ≤ b) :
    (circuit test body cs).length ≤ cs.length * (a + 15*b + a) := by
  induction cs with
  | nil => simp [circuit]
  | cons c cs ih =>
    rw [circuit,List.flatMap_cons,←circuit,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    refine Nat.add_le_add ih ?_
    simp only [guarded,controlled,undo,List.length_append,List.length_map,List.length_reverse]
    have := compileAll_len (body c)
    have := ht c
    have := hb c
    omega

theorem priced (cs : List C) {a b : ℕ} (ht : ∀ c, (test c).length ≤ a)
    (hb : ∀ c, (body c).length ≤ b) (tariff : ℕ) :
    blockPhysical tariff ((circuit test body cs).map Op.localGate) ≤
      cs.length * (a + 15*b + a) * localRate (portWidth p) + 1 := by
  have aux (xs : Pad p n) : blockPhysical tariff (xs.map Op.localGate) ≤
      xs.length * localRate (portWidth p) + 1 := by
    induction xs with
    | nil => simp [blockPhysical]
    | cons g gs ih =>
      have l := (Local.price (portWidth p) g).1
      simp only [blockPhysical,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        Op.physical] at *
      omega
  exact (aux _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (length test body cs ht hb)) _)

variable (e : I → Register p n) (sel : I → C) (U : C → Unitary I)
    (checked : ∀ c, Marks e (fun x => decide (sel x = c)) (test c))
    (valid : ∀ c, Along e (U c) (exec (body c)))
    (same : ∀ x (s t : State I), (∀ y, sel y = sel x → s y = t y) → U (sel x) s x = U (sel x) t x)
include checked valid same

theorem row (cs : List C) (nd : cs.Nodup) (s : State I) (t : State (Register p (reserve n)))
    (h : ∀ x, t (extend (e x)) = s x) (x : I) :
    exec (circuit test body cs) t (extend (e x)) = if sel x ∈ cs then U (sel x) s x else s x := by
  induction cs generalizing s t with
  | nil => rw [ite_eq_right (by simp)]; exact h x
  | cons c cs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have keep : Keeps (fun y => decide (sel y = c)) (U c) := by
      intro y hy a b eq
      have h' : sel y = c := of_decide_eq_true hy
      rw [←h']
      exact same y a b (fun z hz => eq z (decide_eq_true (hz.trans h')))
    let v : State I := WithLp.toLp 2 fun y => if sel y = c then U c s y else s y
    have hv (y : I) :
        exec (guarded (test c) (body c)) t (extend (e y)) = v y := by
      rw [one _ _ _ _ _ (checked c) (valid c) keep s t h]
      simp only [decide_eq_true_eq]
      rfl
    rw [circuit,List.flatMap_cons,←circuit,chain_cat,LinearIsometryEquiv.trans_apply,ih nd v _ hv]
    by_cases hx : sel x = c
    · simp only [hx,ite_eq_right ne,List.mem_cons,true_or,eq_self,ite_true]
      change (if sel x = c then U c s x else s x) = _
      rw [ite_eq_left hx]
    · simp only [List.mem_cons,hx,false_or]
      split
      · apply same
        intro y hy
        change (if sel y = c then U c s y else s y) = s y
        exact ite_eq_right (by rw [hy]; exact hx)
      · exact ite_eq_right hx

theorem mux [Fintype C] (V : Unitary I)
    (matchRow : ∀ (x : I) (s : State I), U (sel x) s x = V s x) :
    Along (fun x => extend (e x)) V (exec (circuit test body Finset.univ.toList)) := by
  intro s t eq x
  rw [row test body e sel U checked valid same _ (Finset.nodup_toList _) s t eq,
    ite_eq_left (by simp),matchRow]

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint

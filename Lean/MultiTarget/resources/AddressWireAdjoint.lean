import AddressWireCost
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

/-! Adjoint generation is structural. Both logical queries are
self-adjoint on the entire extended workspace for every fixed tape and
table, irrespective of the validity of a raw address. -/
def Instr.dagger : Instr p w → Instr p w
  | .legacy g => .legacy g.dagger
  | .write i j => .write i j
  | .read j i => .read j i
  | .queryT => .queryT
  | .queryH => .queryH

def dagger (xs : List (Instr p w)) := xs.reverse.map Instr.dagger

theorem Instr.dagger_run (g : Instr p w) (h : Tape p) (T : Table p) :
    gate h T g.dagger.lower = (gate h T g.lower).symm := by
  cases g with
  | legacy a =>
    simp only [Instr.dagger,Instr.lower,gate,Program.reserve_run]
    have ha : (a.dagger.lower.lower h).run T = ((a.lower.lower h).run T).symm :=
      a.dagger_run h T
    rw [ha]
    rfl
  | write i j =>
    change send i j = (send i j).symm
    simp only [send,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | read j i =>
    change receive j i = (receive j i).symm
    simp only [receive,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | queryH =>
    let u := xorGate (privateView p w) (privateCode p) h
    change u = u.symm
    apply LinearIsometryEquiv.ext
    intro v
    apply u.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    obtain ⟨⟨a,b,r⟩,rfl⟩ := (privateView p w).symm.surjective i
    unfold u
    rw [Program.xor_apply,Program.xor_apply,QROM.wordXor_cancel]
  | queryT =>
    let u := Shared.query (publicView p w) (publicCode p) T
    change u = u.symm
    apply LinearIsometryEquiv.ext
    intro v
    apply u.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    obtain ⟨⟨a,b,r⟩,rfl⟩ := (publicView p w).symm.surjective i
    unfold u
    rw [Shared.query_apply,Shared.query_apply,QROM.wordXor_cancel]

theorem dagger_run (xs : List (Instr p w)) (h : Tape p) (T : Table p) :
    gate h T (run (dagger xs)) = (gate h T (run xs)).symm := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    rw [dagger,List.reverse_cons,List.map_append,List.map_singleton,run_append]
    change (gate h T (run (dagger xs))).trans
      ((gate h T g.dagger.lower).trans (LinearIsometryEquiv.refl ℂ _)) =
        ((gate h T g.lower).trans (gate h T (run xs))).symm
    rw [ih,g.dagger_run,LinearIsometryEquiv.symm_trans]
    ext v i
    rfl

theorem Instr.dagger_price (g : Instr p w) (q : ℕ) :
    g.dagger.price q = g.price q := by
  cases g with
  | legacy g => exact g.dagger_cost q
  | _ => rfl

theorem dagger_length (xs : List (Instr p w)) : (dagger xs).length = xs.length := by
  simp [dagger]

theorem dagger_charge (q : ℕ) (xs : List (Instr p w)) :
    charge q (dagger xs) = charge q xs := by
  simp [charge,dagger,List.map_reverse,Function.comp_def,Instr.dagger_price]

theorem dagger_cost (q : ℕ) (xs : List (Instr p w)) : bill q (dagger xs) = bill q xs :=
  congrArg (·+1) (dagger_charge q xs)

theorem Instr.dagger_weighted (g : Instr p w) (v x y : ℕ) :
    g.dagger.lower.weighted v x y = g.lower.weighted v x y := by
  cases g with
  | legacy g =>
    rw [Instr.dagger,Instr.lower,Instr.lower,Program.weighted_reserve,Program.weighted_reserve]
    cases g <;> rfl
  | _ => rfl

theorem weighted (xs : List (Instr p w)) (v x y : ℕ) :
    (run xs).weighted v x y = (xs.map (fun g => g.lower.weighted v x y)).sum + y := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons g gs ih =>
    rw [run,Program.weighted,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem dagger_weighted (xs : List (Instr p w)) (v x y : ℕ) :
    (run (dagger xs)).weighted v x y = (run xs).weighted v x y := by
  rw [weighted,weighted]
  simp only [dagger,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def]
  exact congrArg (fun k : Instr p w → ℕ => (xs.map k).sum+y)
    (funext fun g => g.dagger_weighted v x y)

theorem dagger_calls (xs : List (Instr p w)) :
    (run (dagger xs)).calls = (run xs).calls := by
  rw [Program.weighted_calls,Program.weighted_calls,dagger_weighted]

theorem dagger_queries (xs : List (Instr p w)) (c : Coins p q) :
    (compile c (dagger xs)).queries = (compile c xs).queries := by
  rw [queries,queries,dagger_weighted]

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

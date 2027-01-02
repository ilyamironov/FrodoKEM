import RoutePlace
import StructExprLut

/-! A CNOT sweep XORs each source bit into its own destination. The
sources may repeat, provided none of them is a destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open AddressWire.Install (Moves)
open StructExpr (Goes)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {n m : ℕ}

def copy (p : Profile) (s t : Fin m → Fin (n+1)) : List (AddressWire.Instr p (n+1)) :=
  (List.finRange m).map fun k => .legacy (.localGate (.cx (s k) (t k)))

theorem copy_length (p : Profile) (s t : Fin m → Fin (n+1)) :
    (copy p s t).length = m := by
  rw [copy,List.length_map,List.length_finRange]

variable {s t : Fin m → Fin (n+1)}

theorem copy_elementary (p : Profile) (apart : ∀ k l, s k ≠ t l) :
    ∀ g ∈ copy p s t, MarkGate.Elementary g := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact apart k k

private theorem sweep (H : Type) [Fintype H] (inj : Function.Injective t)
    (apart : ∀ k l, s k ≠ t l) (is : List (Fin m)) (nd : is.Nodup)
    (x y : Word (n+1))
    (away : ∀ r, (∀ k ∈ is, r ≠ t k) → y r = x r)
    (change : ∀ k ∈ is, y (t k) = (x (t k) ^^ x (s k))) :
    Goes (is.map (fun k => Local.cx (H:=H) (s k) (t k))) x y := by
  induction is generalizing x with
  | nil =>
    rw [show y = x from funext fun r => away r (by simp)]
    exact fun _ _ => rfl
  | cons k l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    refine (StructExpr.copy H x (apart k k)).cat (ih tail _ ?_ ?_)
    · intro r hr
      by_cases e : r = t k
      · subst r
        rw [put_here]
        exact change k (by simp)
      rw [other _ _ e]
      exact away r (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro e hr)
    · intro j hj
      have hjk : t j ≠ t k := inj.ne (fun e => fresh (e ▸ hj))
      rw [other _ _ hjk,other _ _ (apart j k)]
      exact change j (List.mem_cons_of_mem k hj)

theorem copy_moves {p : Profile} (inj : Function.Injective t) (apart : ∀ k l, s k ≠ t l)
    (h : Tape p) (T : Table p) (x y : AddressWire.Space p (n+1))
    (bus : y.1 = x.1) (header : y.2.1 = x.2.1)
    (away : ∀ r, (∀ k, r ≠ t k) → y.2.2 r = x.2.2 r)
    (change : ∀ k, y.2.2 (t k) = (x.2.2 (t k) ^^ x.2.2 (s k))) :
    Moves (Assembly.gate h T (AddressWire.run (copy p s t))) x y := by
  let ops := (List.finRange m).map (fun k => Local.cx (H:=Header p) (s k) (t k))
  have coding : copy p s t = (ops.map Op.localGate).map AddressWire.Instr.legacy := by
    simp only [ops,copy,List.map_map,Function.comp_def]
  have step : Moves (Assembly.gate h T (UniformGate.block (ops.map Op.localGate)))
      x.2 y.2 := by
    intro ψ
    rw [Structural.Control.block_eq]
    change Structural.Control.chain ops ψ (y.2.1,y.2.2) = _
    rw [header]
    exact sweep (Header p) inj apart _ (List.nodup_finRange m) x.2.2 y.2.2
      (fun r hr => away r (fun k => hr k (List.mem_finRange k)))
      (fun k _ => change k) x.2.1 ψ
  rw [coding]
  change Moves _ (x.1,x.2) (y.1,y.2)
  rw [bus]
  exact step.along (AddressWire.legacy_ok _ h T x.1)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Collect

import ReaderRank
import DirectEventPlace
import StructPortRouteLayer

/-! A reversible device writes by XOR. It is parameterized by the
placement of its wires, so its caller can safely retain previous frames. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware
open QuantumPuncture Structural.Control NormalForm.BitCircuit
open QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {I O J A B H : Type} {n : ℕ}

abbrev Fn (I O : Type) := (I → Bool) → O → Bool

structure Device {I O : Type} (f : Fn I O) where
  Room : Type
  finite : Fintype Room
  rank : @Rank Room finite
  gates : ℕ
  emit : {n : ℕ} → Wiring I O Room n → (H : Type) → List (Local H n)
  length : ∀ {n} (w : Wiring I O Room n) (H : Type), (emit w H).length ≤ gates
  plain : ∀ {n} (w : Wiring I O Room n) (H : Type) g, g ∈ emit w H → StructExpr.simple g
  ok : ∀ {n} (w : Wiring I O Room n) {H : Type} [Fintype H] (x : Core H n),
    (∀ j, x.2 (w.tmp j) = false) →
    ∀ s, chain (emit w H) s (add w.dst x (f (x.2 ∘ w.src))) = s x

def Device.bits {f : Fn I O} (a : Device f) := @Fintype.card a.Room a.finite

def eval (F : O → Expr I) : Fn I O := fun x i => (F i).eval x

variable [Fintype O] (F : O → Expr I)

abbrev Room0 (F : O → Expr I) := Fin (3*layerCost F+2)

def route (w : Wiring I O (Room0 F) n) :
    StructPort.Route.Layer F n (layerCost F) :=
  ⟨w.src,w.dst,w.tmp,w.apart,w.away,w.far,w.tmp.injective,le_rfl⟩

variable [Rank O]

def single : Device (eval F) where
  Room := Room0 F
  finite := inferInstance
  rank := inferInstanceAs (Rank (Fin (3*layerCost F+2)))
  gates := 78 * layerCost F
  emit w H := (Rank.ordered O).flatMap ((route F w).issue H)
  length w H := ((route F w).budget_list _ (Rank.nodup_ordered O) Rank.mem_ordered H 0).1
  plain w H g hg := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    exact StructExpr.plain _ _ _ _ _ g hj
  ok w _ _ x h s := by
    have a := (route F w).action_list _ (Rank.nodup_ordered O) Rank.mem_ordered
      (x.2 ∘ w.src) (store w.dst x)
      (read_away w.dst w.src w.apart x)
      (fun y i => (other w.dst x y _ (fun j => w.far j i)).trans (h i))
      (put w.dst x) (x.2 ∘ w.dst) s
    rw [self,QuantumSparseStorage.SlotGates.copied_eval] at a
    exact a

theorem single_bits : (single F).bits = 3*layerCost F + 2 := Fintype.card_fin _

theorem single_gates : (single F).gates = 78*layerCost F := rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Hardware

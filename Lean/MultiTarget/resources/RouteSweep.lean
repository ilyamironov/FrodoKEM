import RouteTypes

/-! Each routed pin toggles one bit of the operand bank. The same code
    clears an already filled bank on the reverse visit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open AddressWire.Install (Moves)

section
variable {p : Profile} {w n : ℕ} {I : Type}
    (order : List I) (dst : I → Fin n)
    (inj : Function.Injective dst) (surj : Function.Surjective dst)
    (nd : order.Nodup) (all : ∀ t, t ∈ order)
    (xs : I → List (AddressWire.Instr p w)) (h : Tape p) (T : Table p)
    (label : Bits n → AddressWire.Space p w) (v : Bits n)
    (one : ∀ i b, Moves (Assembly.gate h T (AddressWire.run (xs i))) (label b)
      (label (Physical.HeaderGate.put b (dst i) (v (dst i)))))

include inj surj nd all one in
theorem sweep_moves (b : Bits n) :
    Moves (Assembly.gate h T (AddressWire.run (order.flatMap xs))) (label b)
      (label (fun j => b j ^^ v j)) := by
  have loop (ys : List I) (unique : ys.Nodup) (r : Bits n) :
      Moves (Assembly.gate h T (AddressWire.run (ys.flatMap xs))) (label r)
        (label (fun j => if j ∈ ys.map dst then r j ^^ v j else r j)) := by
    induction ys generalizing r with
    | nil =>
      simp only [List.map_nil,List.not_mem_nil,ite_false]
      exact fun _ => rfl
    | cons i l ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      have outside : dst i ∉ l.map dst := by
        intro hit
        obtain ⟨a,ha,e⟩ := List.mem_map.mp hit
        exact fresh (inj e ▸ ha)
      rw [List.flatMap_cons,AddressWire.run_append]
      have next := (one i r).next (ih tail _)
      refine Eq.mp (congrArg (fun t => Moves _ (label r) (label t)) ?_) next
      funext j
      by_cases hj : j = dst i
      · subst j
        simp [outside]
      · simp only [List.map_cons,List.mem_cons,hj,false_or,other _ _ hj]
  have hit (j : Fin n) : j ∈ order.map dst := by
    obtain ⟨i,rfl⟩ := surj j
    exact List.mem_map.mpr ⟨i,all i,rfl⟩
  simpa only [hit,ite_true] using loop order nd b

end

def order (p : Profile) (u : ℕ) : List (Fin u × Pin p) :=
  (List.finRange u).flatMap (fun v => (Rank.ordered (Pin p)).map (Prod.mk v))

theorem order_nodup (p : Profile) (u : ℕ) : (order p u).Nodup :=
  (List.nodup_finRange u).product (Rank.nodup_ordered _)

theorem order_all (p : Profile) (u : ℕ) (t : Fin u × Pin p) : t ∈ order p u :=
  List.mem_product.mpr ⟨List.mem_finRange t.1,Rank.mem_ordered t.2⟩

theorem order_length (p : Profile) (u : ℕ) : (order p u).length = dataBits p u := by
  change (List.finRange u ×ˢ Rank.ordered (Pin p)).length = _
  rw [List.length_product,List.length_finRange,Rank.length_ordered]
  rfl

theorem src_bijective (p : Profile) (u : ℕ) :
    Function.Bijective (source (J:=Pin p) u) :=
  ((Equiv.prodCongr (Equiv.refl (Fin u)) (Rank.enum (Pin p)).symm).trans
    finProdFinEquiv).bijective

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route

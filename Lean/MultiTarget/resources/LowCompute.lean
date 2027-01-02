import LowSummary
import LowExpr
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {u n k : ℕ} (B : Board p u n k)
variable (h : Tape p) (T : Table p)
local notation "op" => fun xs => Assembly.gate h T (AddressWire.run xs)

theorem frames_inj (b : Fin 3) : Function.Injective (frames B b) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val k) (B.fresh e))

theorem aux_inj : Function.Injective (aux B) :=
  fun _ _ e => Fin.ext (congrArg (@Fin.val k) (B.fresh e))

theorem check_moves (r : Fin u × Fin 3) (x : AddressWire.Space p n)
    (cl : ∀ j, x.2.2 (B.stack j) = false) :
    Moves (op (checkBit B r)) x
      (x.1,x.2.1,put x.2.2 (B.bit r) (summary p (x.2.2 ∘ B.input) r)) := by
  let e := probe p r.2
  let s := fun t => B.input (r.1,t)
  have step : Moves (Assembly.gate h T
      (UniformGate.block ((Low.emit (Header p) e s (B.bit r) (frames B r.2)).map Op.localGate)))
      x.2 (x.2.1,put x.2.2 (B.bit r) (e.eval (x.2.2 ∘ s))) := by
    intro ψ
    rw [Structural.Control.block_eq]
    exact Low.ok e s (B.bit r) (frames B r.2) (fun _ => B.apart _ _)
      (fun _ _ => B.clean _ _) (fun _ => B.free _ _) (frames_inj B r.2)
      x.2 (fun _ => cl _) ψ
  exact step.along (AddressWire.legacy_ok _ h T x.1)

/-- Each destination is XORed exactly once, without restrictions on
the old destination values. This covers the erasing pass as well. -/
theorem scan_moves (l : List (Fin u × Fin 3)) (nd : l.Nodup)
    (x : AddressWire.Space p n) (cl : ∀ j, x.2.2 (B.stack j) = false) :
    ∃ y : Bits n, Moves (op (l.flatMap (checkBit B))) x (x.1,x.2.1,y) ∧
      (∀ j, (∀ t ∈ l, j ≠ B.bit t) → y j = x.2.2 j) ∧
      ∀ t ∈ l, y (B.bit t) = (x.2.2 (B.bit t) ^^ summary p (x.2.2 ∘ B.input) t) := by
  induction l generalizing x with
  | nil => exact ⟨x.2.2,fun _ => rfl,fun _ _ => rfl,fun t ht => by simp at ht⟩
  | cons r l ih =>
    obtain ⟨ne,unique⟩ := List.nodup_cons.mp nd
    let v := summary p (x.2.2 ∘ B.input) r
    let w := put x.2.2 (B.bit r) v
    have same : w ∘ B.input = x.2.2 ∘ B.input := funext fun i => other _ _ (B.apart i r)
    have fr (j) : w (B.stack j) = false := (other _ _ (B.free r j).symm).trans (cl j)
    obtain ⟨y,m,f,g⟩ := ih unique (x.1,x.2.1,w) fr
    simp only [List.flatMap_cons]
    rw [AddressWire.run_append]
    refine ⟨y,(check_moves B h T r x cl).next m,?_,?_⟩
    · intro j hj
      exact (f j (fun t ht => hj t (List.mem_cons_of_mem _ ht))).trans
        (other _ _ (hj _ List.mem_cons_self))
    · intro t ht
      rcases List.mem_cons.mp ht with eq|mem
      · subst t
        exact (f (B.bit r) (fun t ht => B.bits.ne (fun e => ne (e.symm ▸ ht)))).trans (put_here ..)
      · have diff := B.bits.ne (show t ≠ r from fun e => ne (e ▸ mem))
        have eq : y (B.bit t) = (w (B.bit t) ^^ summary p (w ∘ B.input) t) := g t mem
        rw [same,show w (B.bit t) = x.2.2 (B.bit t) from other _ _ diff] at eq
        exact eq

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low

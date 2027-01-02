import BitDemand
import Storage
import UniformMachine

/-! A lower bound for the atomic-token output model. Even an arbitrarily
long computation cannot print a new literal unless that literal occurs
in a transition. In particular this applies to a single variable digest
row of the projected loader. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {α : Type} [Fintype α] (m : Machine α)

def alphabet : Finset (Option α) :=
  Finset.univ.image (fun i : Fin m.states × Option Bool × Option Bool =>
    (m.delta i.1 i.2.1 i.2.2).emit)

theorem available (n : ℕ) (x : List Bool) (k : ℕ) (s : List α)
    (h : m.emits n x k s) (t : α) (mem : t ∈ s) : some t ∈ alphabet m := by
  rw [← h.2,Config.output,List.mem_reverse] at mem
  have aux (j : ℕ) (c : Config m.states α) (ok : t ∈ c.rev → some t ∈ alphabet m)
      (out : t ∈ (m.fromConfig j c).rev) : some t ∈ alphabet m := by
    induction j generalizing c with
    | zero => exact ok out
    | succ j ih =>
      refine ih (m.step c) ?_ out
      unfold Machine.step
      cases e : c.state with
      | none => exact ok
      | some i =>
        simp only [List.mem_append,Option.mem_toList]
        rintro (a|a)
        · exact Finset.mem_image.mpr ⟨(i,c.input.head,c.work.head),Finset.mem_univ _,a⟩
        · exact ok a
  exact aux k (m.init n x) (by simp [Machine.init]) mem

theorem literal_limit {A : Type} [Fintype A] (f : A → α) (inj : Function.Injective f)
    (all : ∀ i, ∃ n x k s, m.emits n x k s ∧ f i ∈ s) :
    Fintype.card A ≤ m.states * 9 := by
  have b : Finset.univ.image (fun i => some (f i)) ⊆ alphabet m := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨n,x,k,s,h,mem⟩ := all i
    exact available m n x k s h _ mem
  have le := (Finset.card_le_card b).trans (Finset.card_image_le (s:=Finset.univ)
    (f:=fun i : Fin m.states × Option Bool × Option Bool => (m.delta i.1 i.2.1 i.2.2).emit))
  have fi : Function.Injective (fun i => some (f i)) := fun _ _ h => inj (Option.some.inj h)
  rw [Finset.card_image_of_injective _ fi,Finset.card_univ,
    Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool] at le
  exact le

variable {p : Profile} {a : ℕ} (e : Fin a → Location p) (w : ℕ)

def swapToken (r : RowID p) : Token p := (.swap,(initial p 0).1,request r)

theorem printed (i : Fin a) : swapToken (rowOf (e i)) ∈ tokens e w := by
  let r := rowOf (e i)
  let c := Fin.natAdd a (0 : Fin (w+1))
  have ins : Op.localGate (.swap (initial p 0).1 (request r) c) ∈ program e w := by
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_reverse.mpr (covers e i),?_⟩
    simp [batchAt,ask,c]
  have part : swapToken r ∈ Assembler.ins (w:=a+w) (program e w) := by
    refine List.mem_flatMap.mpr ⟨_,ins,?_⟩
    simp [Assembler.instruction,Assembler.issue,swapToken]
  unfold tokens StructPort.stream Assembler.emit
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr part)))

def keyToken (v : Pub p) := swapToken (p:=p) (.inr (.inl v))

theorem atomic_lower (printer : Machine (Token p))
    (all : ∀ v : Pub p, ∃ n x k, ∃ (e : Fin a → Location p) (i : Fin a),
      printer.emits n x k (tokens e w) ∧ rowOf (e i) = .inr (.inl v)) :
    2^(128+8*p.n*p.d) ≤ printer.states * 9 := by
  rw [← Storage.pub_card p]
  apply literal_limit printer keyToken
  · intro x y eq
    exact Sum.inl.inj (congrArg (fun t : Token p => t.2.2.2.1) eq :
      (Sum.inl x : Figure5QuantumCPA.Addr p) = Sum.inl y)
  intro v
  obtain ⟨n,x,k,sel,i,h,eq⟩ := all v
  have g := printed sel w i
  rw [eq] at g
  exact ⟨n,x,k,tokens sel w,h,g⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand

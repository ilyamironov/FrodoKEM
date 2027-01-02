import SynthFieldLoaded
import SynthReaderParse

/-! Gate directories for register transfers and record writes.
The compact register uses one row for a supplied endpoint and two rows
per history slot. A separate fixed row serves the operand-prefix circuit.
Neither directory indexes a field or a derive domain. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField.Indexed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n m t d q k : ℕ}

structure Rows (p : Profile) (n m t : ℕ) where
  plans : Fin m → Plan p n
  bounded : ∀ i, (Wide.emit (plans i).ops).length ≤ t ∧
    blockPhysical 0 (Wide.emit (plans i).ops) ≤ t+1

abbrev board (p : Profile) (n : ℕ) := Wide.span p n + 1

namespace Rows
variable (a : Rows p n m t)

def batch : SynthReader.Batch p (board p n) m t where
  rows i := Wide.emit (a.plans i).ops
  positive := Nat.succ_pos _
  bound i := (a.bounded i).1

def read (i : Fin m) (l : ℕ) (h : Tape p) :=
  (a.batch.read i).map (fun v => ((v.1.lower h).reserve (Bits (l+1)), v.2))

theorem read_eq (i : Fin m) (l : ℕ) (h : Tape p) :
    a.read i l h = some ((a.plans i).circuit l,
      SynthReader.charge (a.batch.rows i) (SynthReader.cap p (board p n) t)) := by
  have eq : (a.plans i).circuit l = ((block (a.batch.rows i)).lower h).reserve (Bits (l+1)) := by
    exact congrArg (fun C : Shared.Circuit p (WidePort.Full.Target p n) => C.reserve (Bits (l+1)))
      (Plan.local_lower _ (Wide.emit_local _ (a.plans i).clear)
        (fun _ => Classical.arbitrary _) h).1
  rw [read,a.batch.correct,Option.map_some,eq]

def time (p : Profile) (n m t : ℕ) :=
  SynthReader.readTime p (board p n) m t + (t+1)

def space (p : Profile) (n m t l : ℕ) :=
  SynthReader.readSpace p (board p n) m t + (portWidth p + board p n + (l+1))

theorem bound (i : Fin m) (l : ℕ) :
    let w := board p n
    let g := SynthReader.cap p w t
    let s := SynthReader.scale p w m t
    let xs := a.batch.rows i
    SynthReader.reader.time s + SynthReader.charge xs g + blockPhysical 0 xs ≤ time p n m t ∧
      ∀ k ≤ SynthReader.reader.time s,
        (SynthReader.reader.machine.run s (a.batch.tape i) k).space +
          (SynthReader.tokens xs).length * slot p (w-1) g +
          (portWidth p + w + (l+1)) ≤ space p n m t l := by
  obtain ⟨ht,hs⟩ := a.batch.cost i
  exact ⟨Nat.add_le_add ht (a.bounded i).2,fun k hk => Nat.add_le_add_right (hs k hk) _⟩

theorem polynomial {P : ℕ → Profile} {N M T L : ℕ → ℕ}
    (hp : Poly fun j => portWidth (P j)) (hn : Poly N) (hm : Poly M) (ht : Poly T)
    (hl : Poly L) :
    Poly (fun j => SynthReader.storage (P j) (board (P j) (N j)) (M j) (T j)) ∧
    Poly (fun j => time (P j) (N j) (M j) (T j)) ∧
    Poly (fun j => space (P j) (N j) (M j) (T j) (L j)) := by
  have one := Poly.const 1
  have hw : Poly (fun j => board (P j) (N j)) :=
    ((hp.add hn).add (hp.add (Poly.const 2))).add one
  obtain ⟨store,cost,ram⟩ := SynthReader.cost_poly hw ht hm hp
  exact ⟨store,cost.add (ht.add one),ram.add ((hp.add hw).add (hl.add one))⟩

end Rows

variable (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q)
    (y : Field p) (a : Option (Derive p))

def atRow : Fin (1+(d+d)) → Plan p (wires p w q k) :=
  Fin.addCases (fun _ => endpointPlan p w q k hk y)
    (Fin.addCases (fun j => savePlan p w q k hk le j.val)
      (fun j => selectionPlan p w q k hk le j.val a))

def selected : Rows p (wires p w q k) (1+(d+d)) (BitRecord.gateBound (Physical.entryWidth p w)) where
  plans := atRow p w q k hk le y a
  bounded := by
    intro j
    unfold atRow
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [Fin.addCases_left]
      have ⟨h,e⟩ := endpoint_price p w q k hk y 0
      have le₁ : BitRecord.gateBound (1+8*p.secBytes) ≤
          BitRecord.gateBound (Physical.entryWidth p w) := by
        unfold Physical.entryWidth BitRecord.gateBound; omega
      have h₁ := h.trans le₁
      refine ⟨h₁,?_⟩
      rw [e]
      exact Nat.add_le_add_right (resources p (Physical.tableWidth p (addressWidth p) (2*(q+q)))
        (2*q*Physical.entryWidth p w)
        (BitRecord.lit (m:=Source.Translate.width p w) (stamp (Classical.arbitrary _) y))
        (reply_room q hk) 0).1 1 |>.trans (Nat.add_le_add_right le₁ 1)
    intro i
    rw [Fin.addCases_right]
    refine Fin.addCases ?_ ?_ i
    · intro z
      rw [Fin.addCases_left]
      have ⟨h,e⟩ := save_price p w q k hk le z.val 0
      refine ⟨h,?_⟩
      rw [e]
      exact Nat.add_le_add_right (by
        simp only [savePlan,record]
        rw [dite_eq_left z.isLt]
        exact (BitRecord.reply_budget p w (addressWidth p) (2*(q+q))
          (Fin.castLE le z) (room q hk) 0).1) 1
    intro z
    rw [Fin.addCases_right]
    have ⟨h,e⟩ := selection_price p w q k hk le z.val a 0
    refine ⟨h,?_⟩
    rw [e]
    exact Nat.add_le_add_right (by
      simp only [selectionPlan,write]
      rw [dite_eq_left z.isLt]
      exact (BitRecord.resources p (Source.Translate.width p w)
        (Physical.tableWidth p (addressWidth p) (2*(q+q))) (constant p w (.inl (.inr a)))
        (Fin.castLE le z) (room q hk) 0).1) 1


@[simp] theorem endpoint_row :
    (selected p w q k hk le y a).plans (Fin.castAdd (d+d) (0 : Fin 1)) =
      endpointPlan p w q k hk y := by
  simp only [selected,atRow,Fin.addCases_left]

@[simp] theorem save_row (j : Fin d) :
    (selected p w q k hk le y a).plans (Fin.natAdd 1 (Fin.castAdd d j)) =
      savePlan p w q k hk le j.val := by
  simp only [selected,atRow,Fin.addCases_left,Fin.addCases_right]

@[simp] theorem selection_row (j : Fin d) :
    (selected p w q k hk le y a).plans (Fin.natAdd 1 (Fin.natAdd d j)) =
      selectionPlan p w q k hk le j.val a := by
  simp only [selected,atRow,Fin.addCases_right]

def loaded (p : Profile) (w a q H k : ℕ) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k) :
    Rows p (Loaded.total p w a q H k) 1 (Operand.price (8*p.secBytes)) where
  plans _ := Loaded.plan p w a q H hk
  bounded _ := by
    have h := Operand.budget p (bytes _ (Classical.arbitrary (Field p)))
      (Source.Translate.width p w) (Physical.tableWidth p a q) (H*Physical.entryWidth p w) 0 hk
    simp only [Loaded.plan]
    rw [Primitive.widen (operand_primitive p (bytes _ (Classical.arbitrary (Field p)))
      (Source.Translate.width p w) (Physical.tableWidth p a q) (H*Physical.entryWidth p w) hk),Placement.length_lift,Placement.physical_lift]
    exact h

end
end Frodo.Security.SeedOnly.UniformGate.SynthField.Indexed

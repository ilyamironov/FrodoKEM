import BitDemand
import BitAddress
import DispatchAdaptiveFixed

/-! The per-user digest bank is a particular request projection. Users
with equal public keys still occupy different words, while their port
request is issued once in each direction. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Source.Adaptive.Readout.Pulse.Fixed (BoardKey Atom evalKey)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u q : ℕ} (keys : Fin u → Pub p)

def row (i : Fin u) : Fetch.RowID p := .inr (.inl (keys i))

def pick (i : Fin (u * width p)) : Fetch.Location p :=
  let j := (finProdFinEquiv (m:=u) (n:=width p)).symm i
  .inr (.inl (keys j.1),j.2)

def distinct := (Finset.univ.image (row keys)).card

theorem row_mem (r : Fetch.RowID p) :
    r ∈ Demand.rows (pick keys) ↔ r ∈ Finset.univ.image (row keys) := by
  rw [Demand.rows,List.mem_dedup,List.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact ⟨((finProdFinEquiv (m:=u) (n:=width p)).symm j).1,Finset.mem_univ _,rfl⟩
  · rintro ⟨j,_,rfl⟩
    let z : Fin (width p) := ⟨0,by have := StructPort.hash_wide p; unfold width; omega⟩
    refine ⟨finProdFinEquiv (j,z),by simp,?_⟩
    simp only [Function.comp_apply,pick,Equiv.symm_apply_apply,Fetch.rowOf,row]

theorem count_rows : (Demand.rows (pick keys)).length = distinct keys := by
  have h : (Demand.rows (pick keys)).toFinset = Finset.univ.image (row keys) := by
    ext i; rw [List.mem_toFinset,row_mem]
  rw [distinct,← h,List.toFinset_card_of_nodup (Demand.rows_nodup _)]

theorem distinct_le : distinct keys ≤ u :=
  Finset.card_image_le.trans (by simp)

theorem charge (v x : ℕ) :
    ((Demand.rows (pick keys)).map (Demand.requestPrice v x)).sum = distinct keys * v := by
  have same : (Demand.rows (pick keys)).map (Demand.requestPrice v x) =
      (Demand.rows (pick keys)).map (fun _ => v) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((row_mem keys r).mp hr)
    rfl
  rw [same,List.map_const',List.sum_replicate,count_rows,smul_eq_mul]

theorem counts (w v x : ℕ) :
    (Demand.program (pick keys) w).length = u * width p + 8 * distinct keys ∧
    (block (Demand.program (pick keys) w)).weighted v x 0 = 2 * (distinct keys*v) := by
  rw [Demand.size,count_rows,Demand.oracle_bill,charge]
  exact ⟨rfl,rfl⟩

theorem price (w d : ℕ) :
    blockPhysical d (Demand.program (pick keys) w) ≤
      u * width p + u*(2*localRate (portWidth p)+4) +
        2*(u*queryWork d (Figure5LimitedEncoding.bits p))+1 := by
  rw [Demand.primitive_bill,count_rows,charge]
  have e := distinct_le keys
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul e (UniformGate.hash_cost p d)))) _

def bank (h : Tape p) (T : Table p) := Fetch.bit h T ∘ pick keys

def read (x : Bits (u*width p)) (i : Fin u) :=
  (bitsOf p).symm (fun j => x (finProdFinEquiv (i,j)))

theorem read_bank (h : Tape p) (T : Table p) (i : Fin u) :
    read (bank keys h T) i = h (.inl (keys i)) := by
  simp only [read,bank,Function.comp_apply,pick,Equiv.symm_apply_apply,Fetch.bit]
  exact (bitsOf p).symm_apply_apply _

theorem parsed (w : ℕ) (h : Tape p) (T : Table p) :
    let s := parse (u*width p+w) (Demand.tokens (pick keys) w)
    prepared (gate h T s.boot) s.initial =
      Loader.vector (Fetch.view p _ w (bank keys h T,initial p (w+1))) ∧
    ∀ i, read (bank keys h T) i = h (.inl (keys i)) :=
  ⟨Demand.parsed (pick keys) w h T,read_bank keys h T⟩

def board (fb : Fin u → Field p) (i : Fin u) (ct : Source.Cipher p) :
    Option (Derive p) → BoardKey p
  | none => .fallback ct (fb i)
  | some a => .derived ct (keys i) a.2.1

/-- The same four-call reversible processor covers both response arms,
including an existing value of the target word. It uses the projected
digest word, and the pre-key and final addresses are prepared from their
input wires by the measured processor. -/
theorem arms (c : Coins p q) (T : Table p) (fb : Fin u → Field p)
    (i : Fin u) (ct : Source.Cipher p) (a : Option (Derive p)) (r : Field p) :
    let h := PrivateCoins.eval c
    let f := read (bank keys h T)
    let x : Input p := (f i,fb i,ct.1,ct.2,a)
    let y := SeedOnly.response (tables h fb) f i ct.1 ct.2 a
    evalKey h (board keys fb i ct a) = Atom.swap (Stage.blank p) y ∧
    program.foldl (fun z s => dispatch c (Stage.blank p) s z)
      (clean x (Stage.blank p) r) = clean x (Stage.blank p) (Equiv.swap (Stage.blank p) y r) := by
  intro h f x y
  constructor
  · have digest : f i = h (.inl (keys i)) := read_bank _ _ _ _
    unfold y SeedOnly.response
    rw [digest]
    cases a <;> rfl
  · rw [implementation]
    exact answer h _ r f fb i _ _ a

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest

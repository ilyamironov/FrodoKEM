import WideReadPhysical

/-! Disjoint wiring for the history controller, the transform evaluator
and the final masked request. Widths depend only on public shapes. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware

namespace Board
variable {q : ℕ}

def detectTmp (p : Profile) (w u c : ℕ) :=
  A p + (3 * addressCost p u + 2 + (3 * checkCost p w u c + 2))

abbrev Tail (p : Profile) (w u c q : ℕ) :=
  Packed.EndPin p w u ⊕ Unit ⊕ Fin (PackedDetector.F p) ⊕
  Fin (Packed.scratch p w u c q) ⊕ Fin (Shadow.totalSize p u c + 1) ⊕ Fin (detectTmp p w u c)

def tailWidth (p : Profile) (w u c q : ℕ) :=
  Packed.answerWidth p w u + (1 + (PackedDetector.F p +
    (Packed.scratch p w u c q + ((Shadow.totalSize p u c + 1) + detectTmp p w u c))))

theorem tail_count (p : Profile) (w u c q : ℕ) :
    Fintype.card (Tail p w u c q) = tailWidth p w u c q := by
  unfold Tail tailWidth
  rw [Fintype.card_sum,Packed.end_size]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]

def tailIndex (p : Profile) (w u c q : ℕ) : Tail p w u c q ≃ Fin (tailWidth p w u c q) :=
  (Rank.enum _).symm.trans (finCongr (tail_count ..))

abbrev Rack (p : Profile) (w u c q k n : ℕ) :=
  Wiring (domain p w u q k) Unit (Tail p w u c q) n

def recv (j : Packed.EndPin p w u) : Tail p w u c q := .inl j
def lane : Tail p w u c q := .inr (.inl ())
def reply (i : Fin (PackedDetector.F p)) : Tail p w u c q := .inr (.inr (.inl i))
def ctl (i : Fin (Packed.scratch p w u c q)) : Tail p w u c q := .inr (.inr (.inr (.inl i)))
def tr (i : Fin (Shadow.totalSize p u c + 1)) : Tail p w u c q := .inr (.inr (.inr (.inr (.inl i))))
def det (i : Fin (detectTmp p w u c)) : Tail p w u c q := .inr (.inr (.inr (.inr (.inr i))))

def embed {I O : Type} {f : Hardware.Fn I O} (a : Device f) {m : ℕ}
    (bound : a.bits ≤ m) : a.Room ↪ Fin m := by
  letI := a.finite
  letI := a.rank
  exact (Rank.enum _).symm.toEmbedding.trans (Fin.castLEEmb bound)

variable (d : Rack p w u c q k n) (z : Packet p u c)
variable [NeZero u] (idx : Option ℕ) (ops : List (Opcode p)) (limit : ops.length ≤ q)

abbrev control (w q : ℕ) :=
  Packed.controller (Packed.rows z) (Physical.emptyEntry p w) idx (2*q) ops

def controller (limit : ops.length ≤ q) :
    Wiring (Packed.HistoryPin p w (2*q)) (Packed.EndPin p w u)
      (control z idx ops w q).Room n :=
  let f := embed (control z idx ops w q)
    (Packed.controller_cost (Packed.rows z) (Physical.emptyEntry p w) idx (2*q) ops limit).2
  { src := (⟨history p w q k,history_inj p w u q k⟩ : _ ↪ _).trans d.src
    dst := ⟨fun i => d.tmp (recv i),by
      intro i j e; exact Sum.inl.inj (d.tmp.injective e)⟩
    tmp := ⟨fun j => d.tmp (ctl (f j)),by
      intro i j e
      apply f.injective
      simpa [ctl] using d.tmp.injective e⟩
    apart := fun _ _ => d.away _ _
    away := fun _ _ => d.away _ _
    far := fun _ _ h => by cases d.tmp.injective h }

abbrev transform (w q k : ℕ) := (Shadow.total z (span p w q k)).device

def transformLayout : Wiring (domain p w u q k) Unit (transform z w q k).Room n :=
  let f := embed (transform z w q k) (by
    rw [transform,Bennett.Formula.device_bits,Shadow.total_nodes] :
    (transform z w q k).bits ≤ Shadow.totalSize p u c + 1)
  { src := d.src
    dst := ⟨fun _ => d.tmp lane,fun _ _ _ => Subsingleton.elim _ _⟩
    tmp := ⟨fun j => d.tmp (tr (f j)),by
      intro i j e; apply f.injective; simpa [tr] using d.tmp.injective e⟩
    apart := fun _ _ => d.away _ _
    away := fun _ _ => d.away _ _
    far := fun _ _ h => by have e := d.tmp.injective h; simp [lane,tr] at e }

def detectEmbed (w : ℕ) : Room z w ↪ Fin (detectTmp p w u c) := by
  letI := (query p w u).finite
  letI := (query p w u).rank
  letI := (check z w).finite
  letI := (check z w).rank
  have bound : Fintype.card (Room z w) ≤ detectTmp p w u c := by
    unfold Room
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.add_le_add (query_cost p w u).2 (check_cost z w).2) _
  exact (Rank.enum _).symm.toEmbedding.trans (Fin.castLEEmb bound)

def selectWire : Pin p w u → domain p w u q k ⊕ Tail p w u c q
  | .inl i => .inr (recv i)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr (.inl i)) => .inr (reply i)
  | .inr (.inr (.inr (.inl _))) => .inr lane
  | .inr (.inr (.inr (.inr (.inl _)))) => .inl (dirty p w q k)
  | .inr (.inr (.inr (.inr (.inr j)))) => .inl (work p w q k j)

theorem select_inj : Function.Injective (selectWire (p:=p) (w:=w) (u:=u)
    (q:=q) (k:=k) (c:=c)) := by
  rintro (i|i|i|_|_|i) (j|j|j|_|_|j)
  all_goals simp [selectWire,recv,reply,lane,work,dirty,wire]
  all_goals intro e; have h := congrArg Fin.val e; simp [Translate.width] at h; omega

def locate : domain p w u q k ⊕ Tail p w u c q ↪ Fin n :=
  ⟨Sum.elim d.src d.tmp,by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (d.src.injective e)
    · exact (d.away i j e).elim
    · exact (d.away j i e.symm).elim
    · exact congrArg Sum.inr (d.tmp.injective e)⟩

def detectorLayout : Layout z w n where
  src := (⟨selectWire,select_inj⟩ : _ ↪ _).trans (locate d)
  dst := d.dst
  tmp := ⟨fun i => d.tmp (det (detectEmbed z w i)),by
    intro i j e; apply (detectEmbed z w).injective; simpa [det] using d.tmp.injective e⟩
  apart := by
    intro j i
    change locate d (selectWire i) ≠ _
    cases selectWire i with
    | inl t => exact d.apart j t
    | inr t => exact Ne.symm (d.far j t)
  away := by
    intro i j
    change locate d (selectWire i) ≠ locate d (.inr (det (detectEmbed z w j)))
    apply (locate d).injective.ne
    rcases i with i|i|i|i|i|i <;> simp [selectWire,recv,reply,lane,det]
  far := fun _ _ => d.far _ _

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead

import ReaderLeafPatterns

/-! Serialize the actual routed dirty-history update. The live bit
and the two banks have different origins. A record index beyond the
history capacity writes nothing. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Physical Physical.HeaderGate QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Observation
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Assembler (literal)
variable {p : Profile} {w q k d m a : ℕ} {W Q K : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    [LinearOrder (Derive p)]

def tags (p : Profile) : Ops (Token p) := ⟨literal .flip,literal .cx,literal .ccx⟩

theorem routed (p : Profile) (e : Fin m ↪ Fin (w+1)) (xs : List (Physical.HeaderGate.Atom Unit m)) :
    ((Switch.locals (Placement.lift e (xs.map (Record.emit p)))).map
      (Placement.wire (Stage.offsetWires (MatrixOracle.slots p) _))).map
        (fields (w:=MatrixOracle.slots p + w)) =
      xs.map (emit (tags p) (fun i => MatrixOracle.slots p + (e i).val)) := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    conv_rhs => rw [List.map_cons,← ih]
    cases g <;> rfl

theorem record_eq (p : Profile) (f : Fin ((a+1)+k) → ℕ) (j : Scratch a k) (r s t : ℕ)
    (fr : ∀ x, f (Physical.HeaderGate.address 1 k x) = r+x.val)
    (gs : ∀ x, f (Physical.HeaderGate.slot 1 j x) = s+x.val)
    (target : f (Physical.HeaderGate.work a k (0 : Fin 1)) = t) (y : Bool → Bits a) :
    (Record.atoms j (fun _ => false) y (0 : Fin 1)).map (emit (tags p) f) =
      program (tags p) a r s t (fun b => bit (y b)) := by
  have ex (b : Bool) :
      (move j ((),fun _ => false) ((),y b) (0 : Fin 1)).map (emit (tags p) f) =
        exchange (tags p) a r s t (bit (y b)) := by
    simpa only [bit_val] using
      exchange_eq (tags p) f j 0 r s t fr gs target (bit (y b))
  simp only [program,Record.atoms,List.map_append,ex,List.map_cons,List.map_nil,emit,target]

def origin (p : Profile) (w q : ℕ) :=
  MatrixOracle.slots p + (Source.Translate.width p w +
    (1+(8*p.secBytes + tableWidth p (addressWidth p) (Stage.dbRows p q))))

def row (p : Profile) (w q i : ℕ) := origin p w q + entryWidth p w*i

def writing (p : Profile) (w q i j : ℕ) (v : Bool → Value p) :=
  if i < 2*q then program (tags p) (entryWidth p w) (row p w q i) (row p w q (2*q))
    (MatrixOracle.slots p+(Source.Translate.spill p+j))
    (fun b => bit (Record.Sparse.entry (Stage.empty p w) (Value.entry w (v b))))
  else []

theorem writing_eq (i : ℕ) (hk : entryWidth p w+3 ≤ k)
    (j : Fin (w+1)) (v : Bool → Value p) :
    (Stage.saveCode q i hk (fun b => Value.entry w (v b))
      (Fin.natAdd (Source.Translate.spill p) j)).val.map
      (fields (w:=MatrixOracle.slots p+innerWidth p w q k)) =
    writing p w q i j.val v := by
  let a := 8*p.secBytes
  let b := tableWidth p (addressWidth p) (Stage.dbRows p q)
  let target := Fin.natAdd (Source.Translate.spill p) j
  unfold writing Stage.saveCode
  split
  · next h =>
    let l : Fin (2*q) := ⟨i,h⟩
    let e := HistoryGate.route a b target l (entryWidth p w) k
    let f := fun x => MatrixOracle.slots p + (e x).val
    have fr (x : Fin (entryWidth p w)) :
        f (Physical.HeaderGate.address 1 k x) = row p w q i + x.val := by
      have he : (finProdFinEquiv (l,x)).val = x.val + entryWidth p w*i := rfl
      simp only [f,e,HistoryGate.route,Function.Embedding.coeFn_mk,Physical.HeaderGate.address,Fin.addCases_left,
        HistoryGate.tail,Fin.val_natAdd,Fin.val_castAdd,he,row,origin,a,b,Source.Translate.width]
      omega
    have gs (x : Fin (entryWidth p w+3)) :
        f (Physical.HeaderGate.slot 1 (Stage.scratch hk) x) = row p w q (2*q)+x.val := by
      simp only [f,e,HistoryGate.route,Function.Embedding.coeFn_mk,Physical.HeaderGate.slot,Fin.addCases_right,
        HistoryGate.tail,Fin.val_natAdd,Fin.val_castAdd,row,origin,a,b,Source.Translate.width,
        show (Stage.scratch hk x).val = x.val from rfl]
      rw [Nat.mul_comm (2*q)]
      omega
    have live : f (Physical.HeaderGate.work (entryWidth p w) k (0 : Fin 1)) =
        MatrixOracle.slots p + (Source.Translate.spill p + j.val) := by
      simp [f,e,HistoryGate.route,Physical.HeaderGate.work,target]
    let y := fun b => Record.Sparse.entry (Stage.empty p w) (Value.entry w (v b))
    change ((Switch.locals (Placement.lift e
      ((Record.atoms (Stage.scratch hk) (Record.Sparse.entry (Stage.empty p w) (Stage.empty p w)) y
        (0 : Fin 1)).map (Record.emit p)))).map
      (Placement.wire (Stage.offsetWires (MatrixOracle.slots p) _))).map
      (fields (w:=MatrixOracle.slots p+innerWidth p w q k)) = _
    refine (routed (w:=innerWidth p w q k) p e _).trans ?_
    rw [Record.Sparse.entry_zero]
    exact record_eq p f (Stage.scratch hk) _ _ _ fr gs live y
  · rfl

variable {i j : ∀ n, X n → List ℕ → ℕ} {v : ∀ n, X n → List ℕ → Bool → Value p}

def writeReader (work : Counter input d (fun n _ _ => W n))
    (clock : Counter input d (fun n _ _ => Q n))
    (pos : Counter input d i) (target : Counter input d j)
    (read : ∀ b, Read input d (fun n x r => v n x r b)) :
    Indexed input d (missing p) (fun n x r =>
      writing p (W n) (Q n) (i n x r) (j n x r) (v n x r)) := by
  let c := Counter.const (input:=input) (d:=d)
  let count := (c 2).mul clock
  let len := entryReader p work
  let width := (c (Source.Translate.spill p)).add (work.add (c 1))
  let o := (c (MatrixOracle.slots p)).add (width.add
    ((c 1).add ((c (8*p.secBytes)).add (tableReader p clock))))
  let cell := o.add (len.mul pos)
  let tmp := o.add (len.mul count)
  let t := (c (MatrixOracle.slots p)).add ((c (Source.Translate.spill p)).add target)
  let z := reader (zero:=missing p) (ys:=fun n x r b =>
    bit (Record.Sparse.entry (Stage.empty p (W n)) (Value.entry (W n) (v n x r b))))
    (tags p) len cell tmp t (fun b => readValue work (read b))
  exact (Indexed.choose (Read.lt pos count) z Indexed.nil).congr (by
    intro n x r _
    simp only [writing,decide_eq_true_eq]
    rfl)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History

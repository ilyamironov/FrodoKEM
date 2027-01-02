import BitSerial

/-! A binary uniform machine for templates with literal bits and copies
of input fields at arbitrary absolute bit offsets. All offsets count
from the end of the unary index and its delimiter. Each copy walks to
the field, emits its bits and returns, preserving the read tape. The
same finite control works on every input of sufficient length. -/
namespace Frodo.Security.Simulation.UniformCircuit.Serial.Bank

abbrev Plan := List (Bool ⊕ ℕ)

def expand (k : ℕ) (xs : List Bool) (p : Plan) : List Bool :=
  p.flatMap (Sum.elim (fun b => [b]) (fun i => (xs.drop i).take k))

def Fits (k len : ℕ) (p : Plan) := ∀ i, Sum.inr i ∈ p → i+k ≤ len

def copies (p : Plan) := (p.filterMap Sum.getRight?).length

theorem expand_append (k : ℕ) (xs : List Bool) (p q : Plan) :
    expand k xs (p ++ q) = expand k xs p ++ expand k xs q := List.flatMap_append

theorem expand_lit (k : ℕ) (xs bs : List Bool) :
    expand k xs (bs.map Sum.inl) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,expand,List.flatMap_cons,← expand,ih]
    rfl

theorem expand_copy (k : ℕ) (xs : List Bool) (i : ℕ) :
    expand k xs [.inr i] = (xs.drop i).take k := by simp [expand]

theorem fits_append (k len : ℕ) (p q : Plan) :
    Fits k len (p ++ q) ↔ Fits k len p ∧ Fits k len q := by
  simp only [Fits,List.mem_append,or_imp,forall_and]

theorem fits_lit (k len : ℕ) (xs : List Bool) : Fits k len (xs.map Sum.inl) := by
  simp [Fits]

theorem fits_copy (k len i : ℕ) : Fits k len [.inr i] ↔ i+k ≤ len := by
  simp [Fits]

theorem fits_mono {k len len' : ℕ} {p : Plan} (h : Fits k len p) (le : len ≤ len') :
    Fits k len' p := fun i hi => (h i hi).trans le

theorem copies_append (p q : Plan) : copies (p ++ q) = copies p + copies q := by
  simp [copies]

theorem copies_lit (xs : List Bool) : copies (xs.map Sum.inl) = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem copies_copy (i : ℕ) : copies [.inr i] = 1 := rfl

theorem expand_tail (k : ℕ) (xs tail : List Bool) (p : Plan) (h : Fits k xs.length p) :
    expand k (xs ++ tail) p = expand k xs p := by
  unfold expand
  apply List.flatMap_congr
  intro x hx
  cases x with
  | inl => rfl
  | inr i =>
    have := h i hx
    simp only [Sum.elim_inr,List.drop_append_of_le_length (by omega : i ≤ xs.length)]
    exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

/-- The extra microinstruction moves right without emitting a bit. -/
abbrev Op := Option Instr

def seek : ℕ → List Op → List Op
  | 0, ops => ops
  | i+1, ops => none :: (seek i ops ++ [some .rewind])

def field : ℕ → ℕ → List Op
  | 0, _ => []
  | k+1, i => seek i ((copy (k+1)).map some)

def program (k : ℕ) (p : Plan) : List Op :=
  p.flatMap (Sum.elim (fun b => [some (.literal b)]) (field k))

def charge (k : ℕ) : Bool ⊕ ℕ → ℕ
  | .inl _ => 1
  | .inr i => if k = 0 then 0 else 2*(i+k)-1

private theorem seek_length (i : ℕ) (ops : List Op) :
    (seek i ops).length = ops.length + 2*i := by
  induction i with
  | zero => simp [seek]
  | succ i ih =>
    rw [seek,List.length_cons,List.length_append,List.length_singleton,ih]; omega

private theorem copy_count (k : ℕ) : (copy (k+1)).length + 1 = 2*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copy,List.length_cons,List.length_append,List.length_singleton]; omega

theorem field_length (k i : ℕ) : (field k i).length = charge k (.inr i) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [field,seek_length,List.length_map,charge,Nat.succ_ne_zero,ite_false]
    have := copy_count k
    omega

theorem program_length (k : ℕ) (p : Plan) :
    (program k p).length = (p.map (charge k)).sum := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    rw [program,List.flatMap_cons,← program,List.length_append,List.map_cons,List.sum_cons,ih]
    cases o with
    | inl => rfl
    | inr i => rw [Sum.elim_inr,field_length]

private def tick (z : Tape × List Bool) (op : Op) : Tape × List Bool :=
  (z.1.move (op.elim .right Instr.move),(op.bind (Instr.emit z.1.head)).toList ++ z.2)

private def fieldAt (xs : List Bool) (l : List (Option Bool)) : Tape :=
  {Tape.load xs with left := l}

private theorem restore_copy (k : ℕ) (xs : List Bool) (l : List (Option Bool))
    (ys : List Bool) (h : k+1 ≤ xs.length) :
    ((copy (k+1)).map some).foldl tick (fieldAt xs l,ys) =
      (fieldAt xs l,(xs.take (k+1)).reverse ++ ys) := by
  induction k generalizing xs l ys with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons => rfl
  | succ k ih =>
    rcases xs with _|⟨x,_|⟨y,zs⟩⟩
    · simp at h
    · simp at h
    rw [copy,List.map_cons,List.map_append,List.foldl_cons,List.foldl_append]
    change [some Instr.rewind].foldl tick (((copy (k+1)).map some).foldl tick
      (fieldAt (y::zs) (some x::l),x::ys)) = _
    rw [ih _ _ _ (Nat.le_of_succ_le_succ h)]
    simp [tick,Instr.move,Instr.emit,fieldAt,Tape.load,Tape.move,List.append_assoc]

private theorem restore_field (k i : ℕ) (xs : List Bool) (l : List (Option Bool))
    (ys : List Bool) (h : i+k ≤ xs.length) :
    (field k i).foldl tick (fieldAt xs l,ys) =
      (fieldAt xs l,((xs.drop i).take k).reverse ++ ys) := by
  cases k with
  | zero => simp [field]
  | succ k =>
    induction i generalizing xs l with
    | zero => exact restore_copy k xs l ys (by omega)
    | succ i ih =>
      rcases xs with _|⟨x,_|⟨y,zs⟩⟩
      · simp at h
      · simp only [List.length_cons,List.length_nil] at h; omega
      rw [field,seek,List.foldl_cons,List.foldl_append]
      change [some Instr.rewind].foldl tick ((field (k+1) i).foldl tick
        (fieldAt (y::zs) (some x::l),ys)) = _
      rw [ih _ _ (by simp only [List.length_cons] at h ⊢; omega)]
      simp [tick,Instr.move,Instr.emit,fieldAt,Tape.load,Tape.move]

private theorem restore_program (k : ℕ) (p : Plan) (xs : List Bool)
    (l : List (Option Bool)) (ys : List Bool) (h : Fits k xs.length p) :
    (program k p).foldl tick (fieldAt xs l,ys) =
      (fieldAt xs l,(expand k xs p).reverse ++ ys) := by
  induction p generalizing ys with
  | nil => simp [program,expand]
  | cons o p ih =>
    have rest : Fits k xs.length p := fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [program,List.flatMap_cons,←program,List.foldl_append]
    cases o with
    | inl b =>
      change (program k p).foldl tick (fieldAt xs l,b::ys) = _
      rw [ih _ rest]
      simp [expand,List.append_assoc]
    | inr i =>
      rw [Sum.elim_inr,restore_field k i _ _ _ (h i List.mem_cons_self),ih _ rest]
      simp [expand,List.append_assoc]

private def pc (ops : List Op) (i : ℕ) : Option (Fin (ops.length+2)) :=
  if h : i ≤ ops.length then some ⟨i+1,by omega⟩ else none

def machine (ops : List Op) : Machine Bool where
  states := ops.length+2
  start := 0
  delta := fun s b _ =>
    if s.val = 0 then
      ⟨if b = some true then some 0 else pc ops 0, .right, .stay, none, none⟩
    else match ops[s.val-1]? with
      | none => ⟨none, .stay, .stay, none, none⟩
      | some op => ⟨pc ops s.val, op.elim .right Instr.move, .stay, none, op.bind (Instr.emit b)⟩

private def atPC (ops : List Op) (i : ℕ) (z : Tape × List Bool) :
    Config (machine ops).states Bool :=
  ⟨pc ops i,z.1,Tape.blank,z.2⟩

private theorem step_at (ops : List Op) (i : ℕ) (z : Tape × List Bool) (op : Op)
    (h : ops[i]? = some op) :
    (machine ops).step (atPC ops i z) = atPC ops (i+1) (tick z op) := by
  have hl : i ≤ ops.length := by
    by_contra! e
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  have e : pc ops i = some ⟨i+1,by omega⟩ := dite_eq_left hl
  simp [Machine.step,atPC,e,machine,h,tick,Tape.blank,Tape.move]

private theorem finish (ops : List Op) (z : Tape × List Bool) :
    (machine ops).step (atPC ops ops.length z) =
      ⟨none,z.1,Tape.blank,z.2⟩ := by
  have e : pc ops ops.length = some ⟨ops.length+1,by omega⟩ := dite_eq_left le_rfl
  simp [Machine.step,atPC,e,machine,Tape.blank,Tape.move]

private theorem suffix (ops front rest : List Op) (h : ops = front ++ rest)
    (z : Tape × List Bool) :
    (machine ops).fromConfig (rest.length+1) (atPC ops front.length z) =
      let r := rest.foldl tick z
      ⟨none,r.1,Tape.blank,r.2⟩ := by
  induction rest generalizing front z with
  | nil =>
    have e : front.length = ops.length := by simp [h]
    rw [e]
    exact finish ops z
  | cons op rest ih =>
    have e : ops[front.length]? = some op := by
      rw [h,List.getElem?_append_right le_rfl]
      simp
    rw [List.length_cons,Machine.fromConfig,step_at ops _ _ op e]
    have hp : ops = (front ++ [op]) ++ rest := by simp [h]
    simpa only [List.length_append,List.length_singleton,List.foldl_cons] using
      ih (front ++ [op]) hp (tick z op)

private def ready (ops : List Op) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    Config (machine ops).states Bool :=
  ⟨some (machine ops).start,fieldAt (List.replicate n true ++ false::xs) l,Tape.blank,[]⟩

private theorem skip (ops : List Op) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    ∃ l', (machine ops).fromConfig (n+1) (ready ops n xs l) =
      atPC ops 0 (fieldAt xs l',[]) := by
  induction n generalizing l with
  | zero =>
    refine ⟨some false :: l,?_⟩
    cases xs <;> simp [Machine.fromConfig,Machine.step,ready,machine,atPC,fieldAt,Tape.load,
      Tape.move,Tape.blank]
  | succ n ih =>
    have e : (machine ops).step (ready ops (n+1) xs l) =
        ready ops n xs (some true::l) := by
      cases n <;> simp [Machine.step,ready,machine,fieldAt,List.replicate_succ,
        Tape.load,Tape.move,Tape.blank]
    rw [Machine.fromConfig,e]
    exact ih _

def printer (k : ℕ) (p : Plan) := machine (program k p)

theorem emits (k n : ℕ) (p : Plan) (xs : List Bool) (fit : Fits k xs.length p) :
    (printer k p).emits n xs (n + (printer k p).states) (expand k xs p) := by
  let ops := program k p
  have init : (machine ops).init n xs = ready ops n xs [] := by
    cases n <;> simp [Machine.init,ready,fieldAt,List.replicate_succ,Tape.load]
  obtain ⟨l,hl⟩ := skip ops n xs []
  have he := suffix ops [] ops rfl (fieldAt xs l,[])
  simp only [List.length_nil] at he
  have out : ops.foldl tick (fieldAt xs l,[]) =
      (fieldAt xs l,(expand k xs p).reverse ++ []) := restore_program k p xs l [] fit
  change (machine ops).emits n xs (n+(ops.length+2)) _
  rw [show n+(ops.length+2) = n+1+(ops.length+1) by omega]
  rw [Machine.emits,Machine.run,Machine.from_add,init,hl,he]
  simp [out,Config.output]

theorem emits_tail (k n : ℕ) (p : Plan) (xs tail : List Bool) (fit : Fits k xs.length p) :
    (printer k p).emits n (xs ++ tail) (n + (printer k p).states) (expand k xs p) := by
  rw [← expand_tail k xs tail p fit]
  exact emits k n p _ (fits_mono fit (by simp))

theorem states_eq (k : ℕ) (p : Plan) :
    (printer k p).states = (p.map (charge k)).sum + 2 :=
  congrArg (·+2) (program_length k p)

theorem states_copies (k len : ℕ) (p : Plan) (fit : Fits k len p) :
    (printer k p).states + copies p ≤ p.length + 2*len*copies p + 2 := by
  rw [states_eq]
  induction p with
  | nil => simp [copies]
  | cons o p ih =>
    have rest : Fits k len p := fun i hi => fit i (List.mem_cons_of_mem _ hi)
    specialize ih rest
    rw [List.map_cons,List.sum_cons,List.length_cons]
    cases o with
    | inl b =>
      rw [show copies (.inl b::p) = copies p by rfl]
      rw [charge]
      omega
    | inr i =>
      rw [show copies (.inr i::p) = copies p+1 by rfl,Nat.mul_succ,charge]
      have := fit i List.mem_cons_self
      split <;> omega

theorem states_le (k len : ℕ) (p : Plan) (fit : Fits k len p) :
    (printer k p).states ≤ p.length * (2*len+1) + 2 := by
  have h := states_copies k len p fit
  have le : copies p ≤ p.length := List.length_filterMap_le _ _
  have := Nat.mul_le_mul_left (2*len) le
  rw [Nat.mul_comm p.length,Nat.succ_mul]
  omega

theorem space (k n a : ℕ) (p : Plan) :
    (printer k p).space n a (n + (printer k p).states) =
      11*n+9*(printer k p).states+3*a+10 := by
  unfold Machine.space symbolWidth
  rw [Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

theorem live (k n : ℕ) (p : Plan) (xs : List Bool) (j : ℕ)
    (hj : j ≤ n + (printer k p).states) :
    ((printer k p).run n xs j).space ≤ 11*n + 9*(printer k p).states + 3*xs.length + 10 := by
  rw [← space]
  exact ((printer k p).run_space n xs j).trans ((printer k p).space_mono le_rfl hj)

/-- A single printer works for inputs of arbitrary length varying with
the index. The proof uses only a bound on the accessed prefix. -/
def uniform {X : ℕ → Type} (k : ℕ) (p : Plan) (input : ∀ n, X n → List Bool)
    (fit : ∀ n x, Fits k (input n x).length p) :
    Uniform input (fun n x => expand k (input n x) p) where
  machine := printer k p
  time n := n + (printer k p).states
  polynomial := Poly.size.add (Poly.const _)
  generates n x := emits k n p _ (fit n x)

end Frodo.Security.Simulation.UniformCircuit.Serial.Bank

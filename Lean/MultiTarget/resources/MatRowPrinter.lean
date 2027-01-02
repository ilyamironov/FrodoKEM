import UniformMachine

/-! A finite-control printer for a fixed sequence of read and emit
instructions after the unary size delimiter. The printer takes one step
per input-size bit, one per instruction, one for the delimiter and one to
halt. A second machine generates that clock in unary. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer
open Simulation UniformCircuit
variable {α : Type} {n : ℕ}

structure Tick (α : Type) where
  advance : Bool
  emit : Option Bool → Option α

def write (a : α) : Tick α := ⟨false,fun _ => some a⟩

def skip : Tick α := ⟨true,fun _ => none⟩

def stream : List (Tick α) → List Bool → List α
  | [], _ => []
  | a :: xs, bs => (a.emit bs.head?).toList ++ stream xs (if a.advance then bs.tail else bs)

def tape (bs : List Bool) (l : List (Option Bool)) : Tape :=
  {Tape.load bs with left := l}

theorem tape_head (bs : List Bool) (l : List (Option Bool)) :
    (tape bs l).head = bs.head? := by cases bs <;> rfl

theorem tape_step (bs : List Bool) (l : List (Option Bool)) :
    (tape bs l).move .right = tape bs.tail (bs.head? :: l) := by
  cases bs with
  | nil => rfl
  | cons b xs => cases xs <;> rfl

variable [Fintype α]

def machine (unaryTick : Option α) (xs : List (Tick α)) : Machine α where
  states := xs.length+2
  start := 0
  delta i b _ :=
    if i.val = 0 then
      if b = some true then ⟨some 0,.right,.stay,none,unaryTick⟩
      else ⟨some ⟨1,by omega⟩,.right,.stay,none,none⟩
    else if h : i.val-1 < xs.length then
      let a := xs[i.val-1]
      ⟨some ⟨i.val+1,by omega⟩,if a.advance then .right else .stay,.stay,none,a.emit b⟩
    else ⟨none,.stay,.stay,none,none⟩

variable (unaryTick : Option α) (xs : List (Tick α))

private def atOp (i : ℕ) (hi : i ≤ xs.length) (bs : List Bool) (l : List (Option Bool))
    (rev : List α) : Config (machine unaryTick xs).states α :=
  ⟨some ⟨i+1,by change i+1 < xs.length+2; omega⟩,tape bs l,Tape.blank,rev⟩

private theorem op_step (a : Tick α) (i : ℕ) (hi : i < xs.length) (ha : xs[i] = a)
    (bs : List Bool) (l : List (Option Bool)) (rev : List α) :
    (machine unaryTick xs).step (atOp unaryTick xs i hi.le bs l rev) =
      atOp unaryTick xs (i+1) hi (if a.advance then bs.tail else bs)
        (if a.advance then bs.head? :: l else l) ((a.emit bs.head?).toList ++ rev) := by
  simp only [Machine.step,atOp,machine,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
    hi, ha, tape_head, dite_true]
  cases a.advance <;> simp only [↓reduceIte,tape_step,reduceCtorEq] <;> rfl

private theorem suffix (ys zs : List (Tick α)) (h : xs = ys ++ zs) (bs : List Bool)
    (l : List (Option Bool)) (rev : List α) :
    let c := (machine unaryTick xs).fromConfig (zs.length+1)
      (atOp unaryTick xs ys.length (by simp [h]) bs l rev)
    c.state = none ∧ c.output = rev.reverse ++ stream zs bs := by
  induction zs generalizing ys bs l rev with
  | nil =>
    simp only [List.append_nil] at h
    subst ys
    simp [Machine.fromConfig,Machine.step,atOp,machine,Config.output,stream]
  | cons a zs ih =>
    have hi : ys.length < xs.length := by simp [h]
    have ha : xs[ys.length] = a := by simp [h,List.getElem_append_right]
    have eq : xs = (ys ++ [a]) ++ zs := by simp [h]
    rw [Machine.fromConfig,op_step unaryTick xs a _ hi ha]
    have revOpt (o : Option α) : o.toList.reverse = o.toList := by cases o <;> rfl
    simpa only [List.length_cons,List.length_append,List.length_nil,List.reverse_append,revOpt,
      List.append_assoc,stream] using ih (ys ++ [a]) eq (if a.advance then bs.tail else bs)
        (if a.advance then bs.head? :: l else l) ((a.emit bs.head?).toList ++ rev)

private def start (n : ℕ) (bs : List Bool) (l : List (Option Bool)) (rev : List α) :
    Config (machine unaryTick xs).states α :=
  ⟨some (machine unaryTick xs).start,tape (List.replicate n true ++ false :: bs) l,Tape.blank,rev⟩

private theorem begin_step (n : ℕ) (bs : List Bool) (l : List (Option Bool)) (rev : List α) :
    (machine unaryTick xs).step (start unaryTick xs (n+1) bs l rev) =
      start unaryTick xs n bs (some true :: l) (unaryTick.toList ++ rev) := by
  simp only [Machine.step,start,machine,List.replicate_succ,List.cons_append,tape_head,
    List.head?_cons,Fin.val_zero,↓reduceIte,tape_step,List.tail_cons]
  rfl

private theorem begin_end (bs : List Bool) (l : List (Option Bool)) (rev : List α) :
    (machine unaryTick xs).step (start unaryTick xs 0 bs l rev) =
      atOp unaryTick xs 0 (Nat.zero_le _) bs (some false :: l) rev := by
  simp only [Machine.step,start,atOp,machine,List.replicate_zero,List.nil_append,tape_head,
    List.head?_cons,Fin.val_zero,↓reduceIte,tape_step,List.tail_cons,reduceCtorEq,Option.some.injEq]
  rfl

private theorem scan (n : ℕ) (bs : List Bool) (l : List (Option Bool)) (rev : List α) :
    let c := (machine unaryTick xs).fromConfig (xs.length+2+n) (start unaryTick xs n bs l rev)
    c.state = none ∧ c.output = rev.reverse ++ (List.replicate n unaryTick).filterMap id ++ stream xs bs := by
  induction n generalizing l rev with
  | zero =>
    rw [Nat.add_zero,Machine.fromConfig,begin_end]
    simpa using suffix unaryTick xs [] xs rfl bs (some false :: l) rev
  | succ n ih =>
    rw [← Nat.add_assoc _ n 1,Machine.fromConfig,begin_step]
    have h := ih (some true :: l) (unaryTick.toList ++ rev)
    cases unaryTick <;> simpa [List.replicate_succ] using h

theorem emits (n : ℕ) (bs : List Bool) :
    (machine unaryTick xs).emits n bs (xs.length+2+n)
      ((List.replicate n unaryTick).filterMap id ++ stream xs bs) := by
  have h := scan unaryTick xs n bs [] []
  have init : start unaryTick xs n bs [] [] = (machine unaryTick xs).init n bs := by
    cases n <;> simp [start,tape,Machine.init,Tape.load,List.replicate_succ]
  simpa only [init,List.reverse_nil,List.nil_append,Machine.emits,Machine.run] using h

def generate {X : ℕ → Type} (input : ∀ n, X n → List Bool) :
    Uniform input (fun n z => stream xs (input n z)) where
  machine := machine none xs
  time n := xs.length+2+n
  polynomial := (Poly.const _).add Poly.size
  generates n z := by simpa using emits none xs n (input n z)

omit [Fintype α] in
theorem skip_eq (k : ℕ) (bs : List Bool) :
    stream (List.replicate k skip ++ xs) bs = stream xs (bs.drop k) := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,stream]
    change stream (List.replicate k skip ++ xs) bs.tail = _
    rw [ih]
    cases bs <;> simp

omit [Fintype α] in
theorem write_eq (a : α) (k : ℕ) (bs : List Bool) :
    stream (List.replicate k (write a)) bs = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,stream]
    exact congrArg (a :: ·) ih

def clock (k : ℕ) :
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (k+n) true) where
  machine := machine (some true) (List.replicate k (write true))
  time n := k+2+n
  polynomial := (Poly.const _).add Poly.size
  generates n _ := by
    have h := emits (some true) (List.replicate k (write true)) n []
    simpa [write_eq,← List.replicate_add,Nat.add_comm n k] using h

end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Printer

import UniformMachine

/-! A serial printer for a fixed template of literal bits and whole-field
copies. State zero skips the unary size prefix and its delimiter. The
remaining states execute one transition per instruction, then halt.
The final bit in a field is read without moving, so a copy restores the
whole tape exactly and does not visit an extra blank cell. -/
namespace Frodo.Security.Simulation.UniformCircuit.Serial

def expand (xs : List Bool) (plan : List (Option Bool)) : List Bool :=
  plan.flatMap fun o => o.elim xs (fun b => [b])

inductive Instr where
  | literal (b : Bool)
  | take
  | last
  | rewind

def Instr.move : Instr → Tape.Move
  | .literal _ | .last => .stay
  | .take => .right
  | .rewind => .left

def Instr.emit (b : Option Bool) : Instr → Option Bool
  | .literal c => some c
  | .take | .last => b
  | .rewind => none

def copy : ℕ → List Instr
  | 0 => []
  | 1 => [.last]
  | k+2 => .take :: (copy (k+1) ++ [.rewind])

def program (k : ℕ) (plan : List (Option Bool)) :=
  plan.flatMap fun o => o.elim (copy k) (fun b => [.literal b])

theorem length_copy (k : ℕ) : (copy k).length ≤ 2*k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [copy]
  | one => simp [copy]
  | more k _ ih =>
    rw [copy,List.length_cons,List.length_append,List.length_singleton]
    omega

theorem length_program (k : ℕ) (plan : List (Option Bool)) :
    (program k plan).length ≤ 2*plan.length*k + plan.length := by
  induction plan with
  | nil => simp [program]
  | cons o plan ih =>
    rw [program,List.flatMap_cons,←program,List.length_append,List.length_cons,
      Nat.mul_succ,Nat.add_mul]
    have h := length_copy k
    cases o <;> simp only [Option.elim_none,Option.elim_some,List.length_singleton] <;> omega

private def tick (z : Tape × List Bool) (op : Instr) : Tape × List Bool :=
  (z.1.move op.move,(op.emit z.1.head).toList ++ z.2)

private def atField (xs : List Bool) (l : List (Option Bool)) : Tape :=
  {Tape.load xs with left := l}

private theorem copy_restores (xs : List Bool) (l : List (Option Bool)) (ys : List Bool) :
    (copy xs.length).foldl tick (atField xs l,ys) =
      (atField xs l,xs.reverse ++ ys) := by
  induction xs generalizing l ys with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y zs =>
      rw [List.length_cons,List.length_cons,copy,List.foldl_cons,List.foldl_append]
      change [.rewind].foldl tick ((copy (y::zs).length).foldl tick
        (atField (y::zs) (some x::l),x::ys)) = _
      rw [ih]
      simp [tick,Instr.move,Instr.emit,atField,Tape.load,Tape.move,List.append_assoc]

private theorem print_restores (xs : List Bool) (plan : List (Option Bool))
    (l : List (Option Bool)) (ys : List Bool) :
    (program xs.length plan).foldl tick (atField xs l,ys) =
      (atField xs l,(expand xs plan).reverse ++ ys) := by
  induction plan generalizing ys with
  | nil => simp [program,expand]
  | cons o plan ih =>
    rw [program,List.flatMap_cons,←program,List.foldl_append]
    cases o with
    | none =>
      rw [Option.elim_none,copy_restores,ih]
      simp [expand,List.append_assoc]
    | some b =>
      change (program xs.length plan).foldl tick (atField xs l,b::ys) = _
      rw [ih]
      simp [expand,List.append_assoc]

private def pc (ops : List Instr) (i : ℕ) : Option (Fin (ops.length+2)) :=
  if h : i ≤ ops.length then some ⟨i+1,by omega⟩ else none

def machine (ops : List Instr) : Machine Bool where
  states := ops.length+2
  start := 0
  delta := fun s b _ =>
    if s.val = 0 then
      ⟨if b = some true then some 0 else pc ops 0, .right, .stay, none, none⟩
    else match ops[s.val-1]? with
      | none => ⟨none, .stay, .stay, none, none⟩
      | some op => ⟨pc ops s.val, op.move, .stay, none, op.emit b⟩

private def atPC (ops : List Instr) (i : ℕ) (z : Tape × List Bool) :
    Config (machine ops).states Bool :=
  ⟨pc ops i,z.1,Tape.blank,z.2⟩

private theorem step_at (ops : List Instr) (i : ℕ) (z : Tape × List Bool) (op : Instr)
    (h : ops[i]? = some op) :
    (machine ops).step (atPC ops i z) = atPC ops (i+1) (tick z op) := by
  have hl : i ≤ ops.length := by
    by_contra! e
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  have e : pc ops i = some ⟨i+1,by omega⟩ := dite_eq_left hl
  simp [Machine.step,atPC,e,machine,h,tick,Tape.blank,Tape.move]

private theorem finish (ops : List Instr) (z : Tape × List Bool) :
    (machine ops).step (atPC ops ops.length z) =
      ⟨none,z.1,Tape.blank,z.2⟩ := by
  have e : pc ops ops.length = some ⟨ops.length+1,by omega⟩ := dite_eq_left le_rfl
  simp [Machine.step,atPC,e,machine,Tape.blank,Tape.move]

private theorem suffix (ops front rest : List Instr) (h : ops = front ++ rest)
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

private def ready (ops : List Instr) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    Config (machine ops).states Bool :=
  ⟨some (machine ops).start,atField (List.replicate n true ++ false::xs) l,Tape.blank,[]⟩

private theorem skip (ops : List Instr) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    ∃ l', (machine ops).fromConfig (n+1) (ready ops n xs l) =
      atPC ops 0 (atField xs l',[]) := by
  induction n generalizing l with
  | zero =>
    refine ⟨some false :: l,?_⟩
    cases xs <;> simp [Machine.fromConfig,Machine.step,ready,machine,atPC,atField,Tape.load,
      Tape.move,Tape.blank]
  | succ n ih =>
    have e : (machine ops).step (ready ops (n+1) xs l) =
        ready ops n xs (some true::l) := by
      cases n <;> simp [Machine.step,ready,machine,atField,List.replicate_succ,
        Tape.load,Tape.move,Tape.blank]
    rw [Machine.fromConfig,e]
    exact ih _

theorem emits (k n : ℕ) (plan : List (Option Bool)) (xs : List Bool) (len : xs.length = k) :
    (machine (program k plan)).emits n xs (n+1+((program k plan).length+1)) (expand xs plan) := by
  subst k
  let ops := program xs.length plan
  have init : (machine ops).init n xs = ready ops n xs [] := by
    cases n <;> simp [Machine.init,ready,atField,List.replicate_succ,Tape.load]
  obtain ⟨l,hl⟩ := skip ops n xs []
  have he := suffix ops [] ops rfl (atField xs l,[])
  simp only [List.length_nil] at he
  have out : ops.foldl tick (atField xs l,[]) =
      (atField xs l,(expand xs plan).reverse ++ []) := print_restores xs plan l []
  change (machine ops).emits n xs (n+1+(ops.length+1)) _
  rw [Machine.emits,Machine.run,Machine.from_add,init,hl,he]
  simp [out,Config.output]

theorem printer (k : ℕ) (plan : List (Option Bool)) :
    ∃ m : Machine Bool, m.states ≤ 2*(plan.length*k+plan.length)+3 ∧
      ∀ (n : ℕ) (xs : List Bool), xs.length = k →
        m.emits n xs (n+2*(plan.length*k+plan.length)+3) (expand xs plan) := by
  have h := length_program k plan
  rw [Nat.mul_assoc] at h
  refine ⟨machine (program k plan),?_,?_⟩
  · change (program k plan).length + 2 ≤ _
    omega
  intro n xs len
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
    (show n+1+((program k plan).length+1) ≤ n+2*(plan.length*k+plan.length)+3 by omega)
  rw [hd]
  exact Machine.emits_more _ (emits k n plan xs len) d

end Frodo.Security.Simulation.UniformCircuit.Serial

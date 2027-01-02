import UniformMachine

/-! A binary machine that skips the unary index, streams the public
input once up to the blank cell, then writes a fixed sequence of bits.
The number of states is independent of the length of the public input. -/
namespace Frodo.Security.Simulation.UniformCircuit.AppendBits

private def pc (ys : List Bool) (i : ℕ) : Option (Fin (ys.length+3)) :=
  if h : i ≤ ys.length then some ⟨i+2,by omega⟩ else none

def machine (ys : List Bool) : Machine Bool where
  states := ys.length+3
  start := 0
  delta s b _ :=
    if s.val = 0 then
      ⟨if b = some true then some 0 else some ⟨1,by omega⟩,.right,.stay,none,none⟩
    else if s.val = 1 then
      match b with
      | some x => ⟨some ⟨1,by omega⟩,.right,.stay,none,some x⟩
      | none => ⟨pc ys 0,.stay,.stay,none,none⟩
    else match ys[s.val-2]? with
      | some x => ⟨pc ys (s.val-1),.stay,.stay,none,some x⟩
      | none => ⟨none,.stay,.stay,none,none⟩

private def atPC (ys : List Bool) (i : ℕ) (t : Tape) (rev : List Bool) :
    Config (machine ys).states Bool :=
  ⟨pc ys i,t,Tape.blank,rev⟩

private theorem next (ys : List Bool) (t : Tape) (rev : List Bool) (i : ℕ) (b : Bool)
    (e : ys[i]? = some b) :
    (machine ys).step (atPC ys i t rev) = atPC ys (i+1) t (b::rev) := by
  have hi : i ≤ ys.length := by
    by_contra! bad
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  have h : pc ys i = some ⟨i+2,by omega⟩ := dite_eq_left hi
  simp [Machine.step,atPC,h,machine,e,Tape.blank,Tape.move]

private theorem done (ys : List Bool) (t : Tape) (rev : List Bool) :
    (machine ys).step (atPC ys ys.length t rev) = ⟨none,t,Tape.blank,rev⟩ := by
  have h : pc ys ys.length = some ⟨ys.length+2,by omega⟩ := dite_eq_left le_rfl
  simp [Machine.step,atPC,h,machine,Tape.blank,Tape.move]

private theorem write (ys front rest : List Bool) (h : ys = front ++ rest)
    (t : Tape) (rev : List Bool) :
    (machine ys).fromConfig (rest.length+1) (atPC ys front.length t rev) =
      ⟨none,t,Tape.blank,rest.reverse ++ rev⟩ := by
  induction rest generalizing front rev with
  | nil =>
    have e : front.length = ys.length := by simp [h]
    rw [e]
    exact done ys t rev
  | cons b bs ih =>
    have e : ys[front.length]? = some b := by
      rw [h,List.getElem?_append_right le_rfl]
      simp
    rw [List.length_cons,Machine.fromConfig,next ys _ _ _ b e]
    have hp : ys = (front ++ [b]) ++ bs := by simp [h]
    simpa only [List.length_append,List.length_singleton,List.reverse_cons,
      List.append_assoc,List.singleton_append] using ih (front ++ [b]) hp (b::rev)

private def input (xs : List Bool) (l : List (Option Bool)) :=
  {Tape.load xs with left := l}

private def copying (ys xs : List Bool) (l : List (Option Bool)) (rev : List Bool) :
    Config (machine ys).states Bool :=
  ⟨some ⟨1,by change 1 < ys.length+3; omega⟩,input xs l,Tape.blank,rev⟩

private theorem copy (ys xs : List Bool) (l : List (Option Bool)) (rev : List Bool) :
    ∃ t, (machine ys).fromConfig (xs.length+1) (copying ys xs l rev) =
      atPC ys 0 t (xs.reverse ++ rev) := by
  induction xs generalizing l rev with
  | nil =>
    refine ⟨input [] l,?_⟩
    simp [Machine.fromConfig,Machine.step,copying,input,machine,atPC,Tape.load,Tape.blank,Tape.move]
  | cons b bs ih =>
    have e : (machine ys).step (copying ys (b::bs) l rev) =
        copying ys bs (some b::l) (b::rev) := by
      cases bs <;> simp [Machine.step,copying,input,machine,Tape.load,Tape.blank,Tape.move]
    rw [List.length_cons,Machine.fromConfig,e]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (some b::l) (b::rev)

private def ready (ys : List Bool) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    Config (machine ys).states Bool :=
  ⟨some (machine ys).start,input (List.replicate n true ++ false::xs) l,Tape.blank,[]⟩

private theorem skip (ys : List Bool) (n : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    ∃ l', (machine ys).fromConfig (n+1) (ready ys n xs l) =
      copying ys xs l' [] := by
  induction n generalizing l with
  | zero =>
    refine ⟨some false :: l,?_⟩
    cases xs <;> simp [Machine.fromConfig,Machine.step,ready,machine,copying,input,Tape.load,
      Tape.move,Tape.blank]
  | succ n ih =>
    have e : (machine ys).step (ready ys (n+1) xs l) =
        ready ys n xs (some true::l) := by
      cases n <;> simp [Machine.step,ready,machine,input,List.replicate_succ,
        Tape.load,Tape.move,Tape.blank]
    rw [Machine.fromConfig,e]
    exact ih _

theorem emits (ys xs : List Bool) (n : ℕ) :
    (machine ys).emits n xs (n + xs.length + ys.length + 3) (xs ++ ys) := by
  have init : (machine ys).init n xs = ready ys n xs [] := by
    cases n <;> simp [Machine.init,ready,input,Tape.load,List.replicate_succ]
  obtain ⟨l,hl⟩ := skip ys n xs []
  obtain ⟨t,ht⟩ := copy ys xs l []
  have endRun := write ys [] ys rfl t (xs.reverse ++ [])
  simp only [List.length_nil] at endRun
  rw [show n + xs.length + ys.length + 3 = (n+1+(xs.length+1))+(ys.length+1) by omega,
    Machine.emits,Machine.run,Machine.from_add,Machine.from_add _ _ (n+1),init,hl,ht,endRun]
  simp [Config.output]

end Frodo.Security.Simulation.UniformCircuit.AppendBits

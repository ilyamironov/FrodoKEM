import UniformMachine

/-! Copy the first n fields of k bits from a public packet, then write
a fixed suffix. One mark is pushed per unary index bit and popped per
field. The body reads the prefix exactly once and never copies from the
packet tail. Neither the field count nor the tail is in the control. -/
namespace Frodo.Security.Simulation.UniformCircuit.PrefixCopy

variable (k : ℕ) (ys : List Bool)

private def testPC : Option (Fin (k+ys.length+3)) := some ⟨1,by omega⟩

private def copyPC (i : ℕ) : Option (Fin (k+ys.length+3)) :=
  if h : i < k then some ⟨i+2,by omega⟩ else testPC k ys

private def writePC (i : ℕ) : Option (Fin (k+ys.length+3)) :=
  if h : i ≤ ys.length then some ⟨k+2+i,by omega⟩ else none

def machine : Machine Bool where
  states := k+ys.length+3
  start := 0
  delta s b c :=
    if s.val = 0 then
      if b = some true then ⟨some 0,.right,.right,some true,none⟩
      else ⟨testPC k ys,.right,.left,none,none⟩
    else if s.val = 1 then
      if c = some true then ⟨copyPC k ys 0,.stay,.left,none,none⟩
      else ⟨writePC k ys 0,.stay,.stay,c,none⟩
    else if s.val < k+2 then
      ⟨copyPC k ys (s.val-1),.right,.stay,c,b⟩
    else
      match ys[s.val-(k+2)]? with
      | some v => ⟨writePC k ys (s.val-(k+2)+1),.stay,.stay,c,some v⟩
      | none => ⟨none,.stay,.stay,c,none⟩

def time (n : ℕ) := (k+2)*n+ys.length+3

theorem states : (machine k ys).states = k+ys.length+3 := rfl

theorem time_poly : Poly (time k ys) :=
  (((Poly.const _).mul Poly.size).add (Poly.const _)).add (Poly.const _)

theorem space (n a : ℕ) :
    (machine k ys).space n a (time k ys n) =
      (3*n + 3*a + k + ys.length + 13) + 8*time k ys n := by
  unfold Machine.space symbolWidth
  rw [states,Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

theorem live (n : ℕ) (xs : List Bool) (i : ℕ) (hi : i ≤ time k ys n) :
    ((machine k ys).run n xs i).space ≤
      (3*n + 3*xs.length + k + ys.length + 13) + 8*time k ys n := by
  rw [← space]
  exact ((machine k ys).run_space n xs i).trans ((machine k ys).space_mono le_rfl hi)

private def input (xs : List Bool) (l : List (Option Bool)) :=
  {Tape.load xs with left := l}

private def marks (j : ℕ) (r : List (Option Bool)) : Tape :=
  ⟨List.replicate j (some true),none,r⟩

private def stack (j : ℕ) (r : List (Option Bool)) := (marks j r).move .left

private def ready (n j : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    Config (machine k ys).states Bool :=
  ⟨some (machine k ys).start,input (List.replicate n true ++ false::xs) l,marks j [],[]⟩

private def test (xs : List Bool) (l : List (Option Bool)) (w : Tape) (rev : List Bool) :
    Config (machine k ys).states Bool :=
  ⟨testPC k ys,input xs l,w,rev⟩

private def copying (i : ℕ) (xs : List Bool) (l : List (Option Bool))
    (w : Tape) (rev : List Bool) : Config (machine k ys).states Bool :=
  ⟨copyPC k ys i,input xs l,w,rev⟩

private def writing (j : ℕ) (t w : Tape) (rev : List Bool) :
    Config (machine k ys).states Bool :=
  ⟨writePC k ys j,t,w,rev⟩

private theorem skip (n j : ℕ) (xs : List Bool) (l : List (Option Bool)) :
    ∃ l', (machine k ys).fromConfig (n+1) (ready k ys n j xs l) =
      test k ys xs l' (stack (j+n) []) [] := by
  induction n generalizing j l with
  | zero =>
    refine ⟨some false :: l,?_⟩
    cases xs <;> simp [Machine.fromConfig,Machine.step,ready,test,machine,input,Tape.load,
      Tape.move,Tape.blank,stack,marks]
  | succ n ih =>
    have e : (machine k ys).step (ready k ys (n+1) j xs l) =
        ready k ys n (j+1) xs (some true::l) := by
      cases n <;> simp [Machine.step,ready,machine,input,List.replicate_succ,
        Tape.load,Tape.move,marks]
    rw [Machine.fromConfig,e,show j+(n+1) = j+1+n by omega]
    exact ih _ _

private theorem copy_one (i : ℕ) (b : Bool) (xs : List Bool)
    (l : List (Option Bool)) (w : Tape) (rev : List Bool) (hi : i < k) :
    (machine k ys).step (copying k ys i (b::xs) l w rev) =
      copying k ys (i+1) xs (some b::l) w (b::rev) := by
  have e : copyPC k ys i = some ⟨i+2,by omega⟩ := dite_eq_left hi
  have lt : i+2 < k+2 := by omega
  cases xs <;> simp [Machine.step,copying,e,machine,input,Tape.load,Tape.move,Tape.blank,
    lt,show i+2 ≠ 1 by omega]

private theorem copy (xs rest : List Bool) (i : ℕ) (l : List (Option Bool))
    (w : Tape) (rev : List Bool) (h : i+xs.length = k) :
    ∃ l', (machine k ys).fromConfig xs.length (copying k ys i (xs++rest) l w rev) =
      test k ys rest l' w (xs.reverse ++ rev) := by
  induction xs generalizing i l rev with
  | nil =>
    have e : copyPC k ys i = testPC k ys := dite_eq_right (by simp at h; omega)
    exact ⟨l,by simp [Machine.fromConfig,copying,e,test]⟩
  | cons b xs ih =>
    rw [List.length_cons] at h
    rw [List.length_cons,Machine.fromConfig,List.cons_append,copy_one k ys _ _ _ _ _ _ (by omega)]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (i+1) (some b::l) (b::rev) (by omega)

private theorem pop (xs : List Bool) (n : ℕ) (l r : List (Option Bool)) (rev : List Bool) :
    (machine k ys).step (test k ys xs l (stack (n+1) r) rev) =
      copying k ys 0 xs l (stack n (none::r)) rev := by
  simp [Machine.step,test,testPC,machine,stack,marks,List.replicate_succ,
    copying,Tape.move]

private theorem rows (n : ℕ) (xs rest : List Bool) (l r : List (Option Bool))
    (rev : List Bool) (h : xs.length = n*k) :
    ∃ t w, (machine k ys).fromConfig (n*(k+1)+1)
      (test k ys (xs++rest) l (stack n r) rev) =
      writing k ys 0 t w (xs.reverse ++ rev) := by
  induction n generalizing xs l r rev with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst xs
    refine ⟨input rest l,stack 0 r,?_⟩
    simp [Machine.fromConfig,Machine.step,test,testPC,machine,stack,marks,Tape.move,writing]
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have len : (xs.take k).length = k := by rw [List.length_take]; omega
    have tail : (xs.drop k).length = n*k := by rw [List.length_drop]; omega
    have parts : xs ++ rest = xs.take k ++ (xs.drop k ++ rest) := by
      rw [← List.append_assoc,List.take_append_drop]
    obtain ⟨l',step⟩ := copy k ys (xs.take k) (xs.drop k ++ rest) 0 l
      (stack n (none::r)) rev (by omega)
    rw [len] at step
    rw [show (n+1)*(k+1)+1 = (k+(n*(k+1)+1))+1 by rw [Nat.succ_mul]; omega,
      Machine.fromConfig,pop,Machine.from_add,parts,step]
    have join : xs.reverse ++ rev = (xs.drop k).reverse ++ ((xs.take k).reverse ++ rev) := by
      rw [← List.append_assoc,← List.reverse_append,List.take_append_drop]
    rw [join]
    exact ih _ l' _ _ tail

private theorem next (t w : Tape) (rev : List Bool) (i : ℕ) (b : Bool)
    (e : ys[i]? = some b) :
    (machine k ys).step (writing k ys i t w rev) = writing k ys (i+1) t w (b::rev) := by
  have hi : i ≤ ys.length := by
    by_contra! bad
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  have h : writePC k ys i = some ⟨k+2+i,by omega⟩ := dite_eq_left hi
  simp [Machine.step,writing,h,machine,e,Tape.move,
    show k+2+i ≠ 1 by omega]

private theorem done (t w : Tape) (rev : List Bool) :
    (machine k ys).step (writing k ys ys.length t w rev) = ⟨none,t,w,rev⟩ := by
  have h : writePC k ys ys.length = some ⟨k+2+ys.length,by omega⟩ := dite_eq_left le_rfl
  simp [Machine.step,writing,h,machine,Tape.move,
    show k+2+ys.length ≠ 1 by omega]

private theorem write (front rest : List Bool) (h : ys = front ++ rest)
    (t w : Tape) (rev : List Bool) :
    (machine k ys).fromConfig (rest.length+1) (writing k ys front.length t w rev) =
      ⟨none,t,w,rest.reverse ++ rev⟩ := by
  induction rest generalizing front rev with
  | nil =>
    have e : front.length = ys.length := by simp [h]
    rw [e]
    exact done k ys t w rev
  | cons b bs ih =>
    have e : ys[front.length]? = some b := by
      rw [h,List.getElem?_append_right le_rfl]
      simp
    rw [List.length_cons,Machine.fromConfig,next k ys _ _ _ _ b e]
    have hp : ys = (front ++ [b]) ++ bs := by simp [h]
    simpa only [List.length_append,List.length_singleton,List.reverse_cons,
      List.append_assoc,List.singleton_append] using ih (front ++ [b]) hp (b::rev)

theorem emits (n : ℕ) (xs rest : List Bool) (len : xs.length = n*k) :
    (machine k ys).emits n (xs ++ rest) (time k ys n) (xs ++ ys) := by
  have init : (machine k ys).init n (xs ++ rest) = ready k ys n 0 (xs ++ rest) [] := by
    cases n <;> simp [Machine.init,ready,input,marks,List.replicate_succ,Tape.load,Tape.blank]
  obtain ⟨l,h⟩ := skip k ys n 0 (xs ++ rest) []
  rw [Nat.zero_add] at h
  obtain ⟨t,w,hr⟩ := rows k ys n xs rest l [] [] len
  have hw := write k ys [] ys rfl t w (xs.reverse ++ [])
  have clk : time k ys n = (n+1 + (n*(k+1)+1)) + (ys.length+1) := by
    unfold time
    rw [Nat.mul_comm (k+2),Nat.mul_add,Nat.mul_add]; omega
  rw [List.length_nil] at hw
  rw [Machine.emits,Machine.run,clk,Machine.from_add,(machine k ys).from_add _ (n+1) (n*(k+1)+1),init,h,hr,hw]
  simp [Config.output]

end Frodo.Security.Simulation.UniformCircuit.PrefixCopy

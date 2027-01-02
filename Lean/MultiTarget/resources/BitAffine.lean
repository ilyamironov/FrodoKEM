import UniformMachine

/-! A unary affine size and clock generator. On input index n the machine
emits k ones per input one, then emits c more after the delimiter. The
transition table has k+c+2 states, including both counters at zero. -/
namespace Frodo.Security.Simulation.UniformCircuit.Affine

variable (k c : ℕ)

def machine : Machine Bool where
  states := k+c+2
  start := 0
  delta s b _ :=
    if s.val = 0 then
      if b = some true then
        ⟨some ⟨k,by omega⟩,.right,.stay,none,none⟩
      else
        ⟨some ⟨k+1+c,by omega⟩,.stay,.stay,none,none⟩
    else if s.val = k+1 then
      ⟨none,.stay,.stay,none,none⟩
    else
      ⟨some ⟨s.val-1,by omega⟩,.stay,.stay,none,some true⟩

def time (n : ℕ) := (k+1)*n+c+2

private def active (i : ℕ) (h : i ≤ k) (t : Tape) (j : ℕ) :
    Config (machine k c).states Bool :=
  ⟨some ⟨i,by change i < k+c+2; omega⟩,t,Tape.blank,List.replicate j true⟩

private def ending (i : ℕ) (h : i ≤ c) (t : Tape) (j : ℕ) :
    Config (machine k c).states Bool :=
  ⟨some ⟨k+1+i,by change k+1+i < k+c+2; omega⟩,t,Tape.blank,List.replicate j true⟩

private theorem copies (i : ℕ) (h : i ≤ k) (t : Tape) (j : ℕ) :
    (machine k c).fromConfig i (active k c i h t j) =
      active k c 0 (Nat.zero_le _) t (i+j) := by
  induction i generalizing j with
  | zero => simp [Machine.fromConfig]
  | succ i ih =>
    have e : (machine k c).step (active k c (i+1) h t j) =
        active k c i (by omega) t (j+1) := by
      simp [Machine.step,active,machine,List.replicate_succ,Tape.move,Tape.blank,
        show i ≠ k by omega]
    rw [Machine.fromConfig,e,ih,show i+(j+1) = i+1+j by omega]

private theorem finish (i : ℕ) (h : i ≤ c) (t : Tape) (j : ℕ) :
    (machine k c).fromConfig (i+1) (ending k c i h t j) =
      ⟨none,t,Tape.blank,List.replicate (i+j) true⟩ := by
  induction i generalizing j with
  | zero => simp [Machine.fromConfig,Machine.step,ending,machine,Tape.move,Tape.blank]
  | succ i ih =>
    have e : (machine k c).step (ending k c (i+1) h t j) =
        ending k c i (by omega) t (j+1) := by
      simp [Machine.step,ending,machine,List.replicate_succ,Tape.move,Tape.blank]
    rw [Machine.fromConfig,e,ih,show i+(j+1) = i+1+j by omega]

private def start (n : ℕ) (l : List (Option Bool)) (j : ℕ) :=
  active k c 0 (Nat.zero_le _) {Tape.load (List.replicate n true ++ [false]) with left := l} j

private theorem scan (n : ℕ) (l : List (Option Bool)) (j : ℕ) :
    ∃ t, (machine k c).fromConfig (time k c n) (start k c n l j) =
      ⟨none,t,Tape.blank,List.replicate (k*n+c+j) true⟩ := by
  induction n generalizing l j with
  | zero =>
    let t : Tape := ⟨l,some false,[]⟩
    have e : (machine k c).step (start k c 0 l j) = ending k c c le_rfl t j := by
      simp [Machine.step,start,active,ending,machine,t,Tape.load,Tape.move,Tape.blank]
    refine ⟨t,?_⟩
    simp only [time,Nat.mul_zero,Nat.zero_add]
    rw [show c+2 = (c+1)+1 by omega,Machine.fromConfig,e,finish]
  | succ n ih =>
    let t := {Tape.load (List.replicate n true ++ [false]) with left := some true::l}
    have e : (machine k c).step (start k c (n+1) l j) = active k c k le_rfl t j := by
      cases n <;> simp [Machine.step,start,active,machine,t,Tape.load,List.replicate_succ,
        Tape.move,Tape.blank]
    rw [show time k c (n+1) = (k + time k c n)+1 by unfold time; rw [Nat.mul_succ]; omega,
      Machine.fromConfig,e,Machine.from_add,copies]
    rw [Nat.mul_succ,show k*n+k+c+j = k*n+c+(k+j) by omega]
    exact ih _ (k+j)

theorem emits (n : ℕ) :
    (machine k c).emits n [] (time k c n) (List.replicate (k*n+c) true) := by
  have init : (machine k c).init n [] = start k c n [] 0 := by
    cases n <;> simp [Machine.init,start,active,machine,List.replicate_succ,Tape.load]
  obtain ⟨t,h⟩ := scan k c n [] 0
  rw [Machine.emits,Machine.run,init,h]
  simp [Config.output]

def uniform :
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (k*n+c) true) where
  machine := machine k c
  time := time k c
  polynomial := (((Poly.const _).mul Poly.size).add (Poly.const _)).add (Poly.const _)
  generates n _ := emits k c n

theorem costs (n : ℕ) :
    (uniform k c).machine.states = k+c+2 ∧
    (uniform k c).time n = (k+1)*n+c+2 ∧
    (uniform k c).space n 0 = k+c+12+3*n+8*((k+1)*n+c+2) := by
  refine ⟨rfl,rfl,?_⟩
  unfold Uniform.space Machine.space symbolWidth
  rw [Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  simp only [uniform,machine,time]
  omega

def successor :
    Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate ((n+1)*k+c) true) where
  machine := machine k (k+c)
  time := time k (k+c)
  polynomial := (uniform k (k+c)).polynomial
  generates n _ := by
    rw [show (n+1)*k+c = k*n+(k+c) by rw [Nat.mul_comm (n+1),Nat.mul_succ,Nat.add_assoc]]
    exact emits k (k+c) n

theorem successor_costs (n : ℕ) :
    (successor k c).machine.states = k+(k+c)+2 ∧
    (successor k c).time n = (k+1)*n+(k+c)+2 ∧
    (successor k c).space n 0 = k+(k+c)+12+3*n+8*((k+1)*n+(k+c)+2) :=
  costs k (k+c) n

end Frodo.Security.Simulation.UniformCircuit.Affine

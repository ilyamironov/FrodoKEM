import IndexTrie

/-! Online simulation with a bit trie. The execution traverses actual key
prefixes, never an address cover. The largest accessible key length below
is an analysis parameter and is never passed to the algorithm. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5ResidualCPA
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask from SecurityProofs.Figure5.ResidualCPA
variable {O M C : Type} {u : ℕ}

/-- Each private oracle slot is sampled once. Every later query of the
same key, including a query by a different user, sees the stored answer. -/
def run [Fintype O] [Nonempty O] : Lazy.Tree O u M C → Trie O → Result u M C Bool
  | .done v, _ => pure v
  | @Lazy.Tree.draw _ _ _ _ X _ _ k, t =>
      Figure5ResidualCPA.sample (Games.uniform X) >>= fun z => run (k z) t
  | .challenge i m n k, t =>
      Figure5ResidualCPA.ask i m n >>= fun c => run (k c) t
  | .read x k, t =>
    match (t.fetch x).1 with
    | some y => run (k y) t
    | none => Figure5ResidualCPA.sample (Games.uniform O) >>= fun y =>
        run (k y) (t.insert x y).1

def Represents (t : Trie O) (l : Lazy.Cache O) : Prop := ∀ x, t.get x = l.lookup x

theorem Represents.put {t : Trie O} {l : Lazy.Cache O} (h : Represents t l) (x : Bits) (v : O) :
    Represents (t.put x v) ((x,v)::l) := by
  intro y
  by_cases e : y = x
  · subst y; simp
  · have ne : (y == x) = false := beq_eq_false_iff_ne.mpr e
    simp [Trie.get_put, e, ne, h y, List.lookup]

theorem run_from [Fintype O] [Nonempty O] (a : Lazy.Tree O u M C)
    (t : Trie O) (l : Lazy.Cache O) (h : Represents t l) :
    run a t = Lazy.run a l := by
  induction a generalizing t l with
  | done => rfl
  | draw X k ih | challenge _ _ _ k ih =>
    simp only [run,Lazy.run,fun z => ih z t l h]
  | read x k ih =>
    rw [run,Lazy.run,Trie.fetch_eq]
    simp only [h x, Trie.insert_eq,fun z => ih z t l h,fun z => ih z _ _ (h.put x z)]
    cases l.lookup x <;> rfl

theorem run_eq [Fintype O] [Nonempty O] (a : Lazy.Tree O u M C) :
    run a .empty = Lazy.run a [] :=
  run_from a _ _ (fun x => by simp)

def keyWidth [Fintype O] [Fintype C] (a : Lazy.Tree O u M C) :=
  (Lazy.addresses a).sup List.length

theorem keyWidth_le [Fintype O] [Fintype C] (a : Lazy.Tree O u M C) (w : ℕ)
    (h : ∀ x ∈ Lazy.addresses a, x.length ≤ w) : keyWidth a ≤ w :=
  Finset.sup_le h

/-- A path records the five counters (nonterminal steps, address bits
read, fresh oracle cells, work, node allocations). One dispatch is charged
for every instruction including the terminal. A tree descent touches one
record per key bit. A miss pays the additional return pass and allocates
one record per prefix including the root. Sampling the cells themselves
has a separate count, as do source draws and the CPA interface. -/
inductive Path : Lazy.Tree O u M C → Trie O → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | done (v t) : Path (.done v) t 0 0 0 1 0
  | draw {X : Type} [Fintype X] [Nonempty X] {k : X → Lazy.Tree O u M C}
      {t s b h r a} (x : X) :
      Path (k x) t s b h r a → Path (.draw X k) t (s+1) b h (r+1) a
  | challenge {k : C → Lazy.Tree O u M C} {t s b h r a} (i : Fin u) (m n : M) (x : C) :
      Path (k x) t s b h r a → Path (.challenge i m n k) t (s+1) b h (r+1) a
  | hit {k : O → Lazy.Tree O u M C} {t : Trie O} {s b h r a} (x : Bits) (y : O)
      (cached : (t.fetch x).1 = some y) :
      Path (k y) t s b h r a →
      Path (.read x k) t (s+1) (b+x.length) h (r+1+(t.fetch x).2) a
  | miss {k : O → Lazy.Tree O u M C} {t : Trie O} {s b h r a} (x : Bits) (y : O)
      (fresh : (t.fetch x).1 = none) :
      Path (k y) (t.insert x y).1 s b h r a →
      Path (.read x k) t (s+1) (b+x.length) (h+1)
        (r+1+(t.fetch x).2+(t.insert x y).2) (a+(x.length+1))

variable {pr : Lazy.Tree O u M C} {t : Trie O} {s b h r a : ℕ}

theorem path_cost (e : Path pr t s b h r a) :
    h ≤ s ∧ r ≤ 3*b+3*s+1 ∧ a ≤ b+h := by
  induction e with
  | done => simp
  | draw _ _ ih | challenge _ _ _ _ _ ih => omega
  | hit _ _ _ _ ih => rw [Trie.fetch_eq]; dsimp only; omega
  | miss _ _ _ _ ih => rw [Trie.fetch_eq, Trie.insert_eq]; dsimp only; omega

theorem path_steps (e : Path pr t s b h r a) (n : ℕ) (bound : Lazy.Bound pr n) :
    s ≤ n := by
  induction e generalizing n with
  | done => exact Nat.zero_le _
  | draw x _ ih | challenge _ _ _ x _ ih | hit _ x _ _ ih | miss _ x _ _ ih =>
    obtain ⟨pos,rest⟩ := bound
    have := ih _ (rest x)
    omega

theorem path_bits [Fintype O] [Fintype C] (e : Path pr t s b h r a) (w : ℕ)
    (fit : ∀ x ∈ Lazy.addresses pr, x.length ≤ w) : b ≤ w*s := by
  induction e with
  | done => simp
  | draw x _ ih | challenge _ _ _ x _ ih =>
    rw [Nat.mul_succ]
    exact (ih fun y hy => fit y (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hy⟩)).trans
      (Nat.le_add_right _ _)
  | hit x y _ _ ih | miss x y _ _ ih =>
    rw [Nat.mul_succ]
    apply Nat.add_le_add
    · exact ih fun z hz => fit z (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,hz⟩))
    · exact fit x (Finset.mem_insert_self ..)

def Checked (pr : Lazy.Tree O u M C) (t : Trie O) (n w : ℕ) : Prop :=
  ∀ s b h r a, Path pr t s b h r a →
    s ≤ n ∧ b ≤ w*n ∧ h ≤ n ∧ r ≤ (3*w+3)*n+1 ∧ a ≤ (w+1)*n

theorem checked [Fintype O] [Fintype C] (pr : Lazy.Tree O u M C)
    (t : Trie O) (n w : ℕ) (bound : Lazy.Bound pr n)
    (fit : ∀ x ∈ Lazy.addresses pr, x.length ≤ w) : Checked pr t n w := by
  intro s b h r a e
  have hn := path_steps e n bound
  have hw := (path_bits e w fit).trans (Nat.mul_le_mul_left _ hn)
  have cc := path_cost e
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  exact ⟨hn,hw,by omega,by omega,by omega⟩

theorem run_checked [Fintype O] [Fintype C] (a : Lazy.Tree O u M C) (n : ℕ)
    (bound : Lazy.Bound a n) : Checked a .empty n (keyWidth a) :=
  checked a .empty _ _ bound (fun _ h => Finset.le_sup h)

end
end Frodo.Security.Figure5Matching.Resources.Indexed

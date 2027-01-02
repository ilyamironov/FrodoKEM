import PublicGenStart

/-! Execute a binary row generator with its public unary indices on the
work tape. The transition table depends only on the script. The clock
is an upper bound supplied to the proof of termination. All work cells
holding the initial indices are included in the space estimate. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Stack
open Frodo.Security.Simulation UniformCircuit Routine Routine.Streaming
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8500
variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ}
    {word : ∀ n, X n → List ℕ → List Bool} (m : Script input d word)

def scriptCode : Routine.Code m.program.State Bool :=
  fun s j w => (m.program.step s j w).step (m.program.enter id (fun _ => none))

def target : Machine Bool :=
  letI := m.program.finite
  Routine.machine (scriptCode m) m.program.start

def preload (i : ℕ) (raw : List Bool) (r : List ℕ) : Config (target m).states Bool :=
  { (target m).init i raw with work := Tape.load (store r []) }

def run (i : ℕ) (raw : List Bool) (r : List ℕ) (R : ℕ) : List Bool :=
  ((target m).fromConfig (m.time i R) (preload m i raw r)).output

private theorem load_eq (l : List Bool) : clean (Tape.load l) = pos [] l := by
  rw [clean_load]
  cases l <;> rfl

theorem correct (i : ℕ) (z : X i) (r : List ℕ) (R : ℕ)
    (hd : r.length = d) (hR : (store r []).length ≤ R) :
    let cfg := (target m).fromConfig (m.time i R) (preload m i (input i z) r)
    cfg.state = none ∧ cfg.output = word i z r := by
  let _ := m.program.finite
  obtain ⟨k,hk,h⟩ := m.correct i z r [] R hd hR m.program.State (scriptCode m)
    id (fun _ => none) (by intros;rfl)
  obtain ⟨j,v,eq⟩ := Routine.realize (scriptCode m) m.program.start h _ _ []
    (load_eq (List.replicate i true ++ false :: input i z)) (load_eq (store r []))
  let result : Config (target m).states Bool := ⟨none,j,v,(word i z r).reverse ++ []⟩
  change (target m).fromConfig k (preload m i (input i z) r) = result at eq
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
  dsimp only
  rw [ht,Machine.from_add,eq,(target m).halted (c:=result) rfl t]
  exact ⟨rfl,by simp [Config.output,result]⟩

theorem run_eq (i : ℕ) (z : X i) (r : List ℕ) (R : ℕ)
    (hd : r.length = d) (hR : (store r []).length ≤ R) :
    run m i (input i z) r R = word i z r :=
  (correct m i z r R hd hR).2

theorem length (i : ℕ) (raw : List Bool) (r : List ℕ) (R : ℕ) :
    (run m i raw r R).length ≤ m.time i R := by
  rw [run,Config.output,List.length_reverse]
  simpa only [preload,Machine.init,List.length_nil,Nat.zero_add] using
    ((target m).from_bound (m.time i R) (preload m i raw r)).2.2

theorem stack_bits (r : List ℕ) : (store r []).length = 2*r.sum+r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [store_cons,List.length_append,Box.plen,Box.marks_len,ih,List.length_cons,List.sum_cons]
    omega

def space (i inputLen R : ℕ) := (target m).space i (inputLen+R) (m.time i R)

theorem space_bound (i : ℕ) (raw : List Bool) (r : List ℕ) {inputLen R t : ℕ}
    (hin : raw.length ≤ inputLen) (hR : (store r []).length ≤ R) (ht : t ≤ m.time i R) :
    ((target m).fromConfig t (preload m i raw r)).space ≤ space m i inputLen R := by
  have b := (target m).from_bound t (preload m i raw r)
  have left := Tape.load_cells (List.replicate i true ++ false :: raw)
  rw [List.length_append,List.length_replicate,List.length_cons] at left
  have right := Tape.load_cells (store r [])
  have h₁ : (preload m i raw r).input.cells ≤ i+(raw.length+1)+1 := left
  have h₂ : (preload m i raw r).work.cells ≤ (store r []).length+1 := right
  have h₃ : (preload m i raw r).rev.length = 0 := rfl
  unfold Config.space space Machine.space
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (Nat.mul_le_mul_left _ (by omega))

theorem polynomial {L R : ℕ → ℕ} (hL : Poly L) (hR : Poly R) :
    (Poly fun i => m.time i (R i)) ∧ (Poly fun i => space m i (L i) (R i)) := by
  have t := m.poly hR
  have cells := ((Poly.size.add (hL.add hR)).add (Poly.const 3)).add ((Poly.const 2).mul t)
  exact ⟨t,((Poly.const ((target m).states+1)).add ((Poly.const 3).mul cells)).add
    ((Poly.const (symbolWidth Bool+1)).mul t)⟩

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Stack

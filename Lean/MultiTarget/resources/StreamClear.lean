import StreamSim

/-! Discard an entire virtual tape bank, inserting or removing binary
delimiters on the actual single work tape. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}

namespace Box
variable {β : Type}


def eraseStep (_ : Unit) : Box α (Unit ⊕ Unit) :=
  (pull 0).bind fun b =>
    if b then (pull 0).bind fun _ => done (.inl ())
    else done (.inr ())

def erase : Box α Unit := loop eraseStep ()

theorem erase_ok (i : Tape) (x r : Bits) (B : ℕ) (le : (pack x).length+r.length ≤ B) :
    (erase (α:=α)).OK i (frame [] x r) () i (home [] r) []
      ((x.length+1)*(50*(B+1))) := by
  induction x with
  | nil =>
    rw [List.length_nil,zero_add,one_mul]
    apply stop
    unfold eraseStep
    exact chain (pull_ok i [] r false) (done_ok _ _ _)
      (by simp [cost,bank];omega)
  | cons b x ih =>
    simp only [plen,List.length_cons] at le
    specialize ih (by rw [plen];omega)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine again eraseStep (xs:=[]) (t:=()) ?_ ih
    unfold eraseStep
    exact chain (pull_ok i [] (b::pack x ++ r) true)
      (first (pull_ok i [] (pack x ++ r) b) (done_ok _ _ _))
      (by simp [cost,bank];omega)

def clear : ℕ → Box α Unit
  | 0 => done ()
  | n+1 => erase.bind fun _ => clear n

theorem clear_ok (i : Tape) (p : List Bits) (r : Bits) (B : ℕ)
    (le : (bank p).length+r.length ≤ B) :
    (clear p.length (α:=α)).OK i (home p r) () i (home [] r) []
      ((bank p).length*(50*(B+1))+1) := by
  induction p with
  | nil => simp only [show (bank []).length = 0 from rfl,zero_mul]; exact done_ok _ _ _
  | cons x p ih =>
    simp only [bank_cons,List.length_append] at le
    have h := erase_ok (α:=α) i x (bank p ++ r) B (by rw [List.length_append];omega)
    simp only [frame,home,show bank [] = [] from rfl,List.nil_append,← List.append_assoc] at h
    rw [List.length_cons,clear,bank_cons,List.length_append]
    refine chain h (ih (by omega)) ?_
    rw [Nat.add_mul (pack x).length]
    have b : x.length+1 ≤ (pack x).length := by rw [plen];omega
    have := Nat.mul_le_mul_right (50*(B+1)) b
    omega

def execCost (k B : ℕ) :=
  k*stepCost (2*B)+1+(5*B*(50*(5*B+1))+1)

variable [Fintype β] (m : Machine β) (cb : β → Box α Unit)
def execute (u : Cell) : Box α Unit :=
  (sim m cb (some m.start,u,none)).bind fun _ => clear 4

theorem execute_ok (i : Tape) (f : β → List α) (aux : List β → Bits)
    (n : ℕ) (xs : Bits) (ys : List β) (k B : ℕ)
    (size : ∀ zs, zs.length ≤ k → (aux zs).length ≤ B)
    (out : ∀ (b : β) (zs : List β) (p : List Bits), zs.length < k →
      p.length = 4 → (bank p).length ≤ 4*B →
      (cb b).OK i (home p (aux zs)) () i (home p (aux (b::zs))) (f b) (10000*(2*B+1)^2))
    (en : n+xs.length+3+2*k ≤ B)
    (halt : m.emits n xs k ys) :
    (execute m cb (m.init n xs).input.head).OK i (layout (m.init n xs) (aux [])) ()
      i (home [] (aux ys.reverse)) (ys.flatMap f) (execCost k B) := by
  have e := Tape.load_cells (List.replicate n true ++ false::xs)
  simp only [List.length_append,List.length_replicate,List.length_cons] at e
  have e' : (m.init n xs).input.cells+(m.init n xs).work.cells+2*k ≤ B := by
    change (Tape.load _).cells+1+2*k ≤ B
    omega
  obtain ⟨l,eq,h⟩ := sim_ok m cb i f aux k B size out (m.init n xs) k e' (by simp [Machine.init]) halt.1
  let c := m.fromConfig k (m.init n xs)
  change c.output = [] ++ l at eq
  have ev : c.output = ys := halt.2
  rw [ev,List.nil_append] at eq
  subst l
  have rev : c.rev = ys.reverse := by rw [← ev,Config.output,List.reverse_reverse]
  have hb := m.from_bound k (m.init n xs)
  have hi : c.input.cells+c.work.cells ≤ B := by unfold c;omega
  have hr : c.rev.length ≤ k := by simpa only [c,Machine.init,List.length_nil,zero_add] using hb.2.2
  have he : (bank (tapes c)).length ≤ 4*B := by
    have := sides_len c.input
    have := sides_len c.work
    rw [tapes,bank_app,List.length_append]
    omega
  have hv := size c.rev hr
  have g := clear_ok (α:=α) i (tapes c) (aux c.rev) (5*B) (by omega)
  rw [← rev,← List.append_nil (ys.flatMap f)]
  unfold execute execCost
  exact seq h (g.weaken (Nat.add_le_add (Nat.mul_le_mul_right _ (show (bank (tapes c)).length ≤ 5*B by omega)) le_rfl))

end Box
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming

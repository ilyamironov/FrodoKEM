import QWordGateRows

/-! Compute, copy and reverse the static schedule. Work addresses are
ordered as left input, right input, scratch, and output. Only scratch
needs to start at zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
open Frodo.Algebraic
variable {d : ℕ}

def finish (n d : ℕ) (l : List Slot) (bus : Bus) :=
  l ++ plane n bus bus d ++ l.reverse

theorem finish_length (n d : ℕ) (l : List Slot) (bus : Bus) :
    (finish n d l bus).length = 2*l.length+d := by
  simp only [finish,List.length_append,List.length_reverse,plane_len]
  omega

theorem finish_range {t n : ℕ} (d : ℕ) {l : List Slot} (bus : Bus)
    (h : Range t n l) (ht : t ≤ n) : Range t (n+d) (finish n d l bus) := by
  intro g hg
  rw [finish,List.mem_append] at hg
  rcases hg with e|e
  · exact h.join (plane_range n bus bus d) ht (by omega) g e
  · have := h.rev g e; omega

theorem finish_exec {t n : ℕ} {l : List Slot} {bus : Bus} {m : Mem} {v : BitVec d}
    (h : Range t n l) (read : Holds (exec l m) n bus v) (i : ℕ) :
    exec (finish n d l bus) m i =
      if n ≤ i ∧ i < n+d then m i ^^ v.getLsbD (i-n) else m i := by
  let p := exec l m
  let q := exec (plane n bus bus d) p
  have hr := plane_range n bus bus d
  rw [finish,exec_append,exec_append]
  by_cases hi : i < n
  · have same : ∀ j < n, q j = p j := fun j hj => hr.same p j (Or.inl hj)
    rw [h.rev.congr q p same i hi,ite_eq_right (by omega)]
    exact congrFun (exec_inverse l m) i
  · have lo : n ≤ i := by omega
    rw [h.rev.same _ _ (Or.inr lo)]
    by_cases e : i < n+d
    · let j := i-n
      have hj : j < d := by dsimp [j]; omega
      obtain ⟨ok,vj⟩ := read j hj
      have planeEq := plane_bit p n bus bus d j hj ok ok
      rw [show n+j=i by dsimp [j]; omega] at planeEq
      rw [planeEq,ite_eq_left ⟨lo,e⟩,Bool.and_self]
      exact congrArg₂ Bool.xor (h.same m i (Or.inr lo)) vj
    · rw [hr.same _ _ (Or.inr (by omega)),h.same _ _ (Or.inr lo),ite_eq_right (by omega)]

def frame (s : ℕ) (x y z : BitVec d) : Mem :=
  fun i => if i < d then x.getLsbD i else if i < 2*d then y.getLsbD (i-d)
    else if i < 2*d+s then false else z.getLsbD (i-(2*d+s))

theorem inputA (s : ℕ) (x y z : BitVec d) :
    Holds (frame s x y z) (2*d) (line 0) x := by
  intro i hi
  have h : i < 2*d := by omega
  simp [line,pin,frame,hi,h]

theorem inputB (s : ℕ) (x y z : BitVec d) :
    Holds (frame s x y z) (2*d) (line d) y := by
  intro i hi
  have h : d+i < 2*d := by omega
  simp [line,pin,frame,h]

theorem frame_clean (s : ℕ) (x y z : BitVec d) : Clean (frame s x y z) (2*d) s := by
  intro i lo hi
  rw [frame,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi]

theorem finish_frame {s : ℕ} {l : List Slot} {bus : Bus} {x y z v : BitVec d}
    (h : Range (2*d) (2*d+s) l)
    (read : Holds (exec l (frame s x y z)) (2*d+s) bus v) :
    exec (finish (2*d+s) d l bus) (frame s x y z) = frame s x y (z ^^^ v) := by
  funext i
  rw [finish_exec h read]
  by_cases hi : i < 2*d+s
  · rw [ite_eq_right (by omega)]
    simp only [frame,hi,ite_true]
  · have h₂ : ¬ i < 2*d := by omega
    have h₁ : ¬ i < d := by omega
    simp only [frame,h₁,h₂,hi,ite_false,BitVec.getLsbD_xor]
    split
    · rfl
    · rw [BitVec.getLsbD_of_ge v (i-(2*d+s)) (by omega),Bool.xor_false]

def addSlots (d : ℕ) :=
  finish (2*d+2*d) d (add (2*d) (line 0) (line d) d) (sums (2*d))

def mulSlots (d : ℕ) :=
  finish (2*d+3*(d*d)) d (mul (2*d) d (line 0) (line d) d) (prev (2*d) d d)

theorem addSlots_length (d : ℕ) : (addSlots d).length = addGates d := by
  rw [addSlots,finish_length,add_length,addGates_eq]; omega

theorem mulSlots_length (d : ℕ) : (mulSlots d).length = mulGates d := by
  rw [mulSlots,finish_length,mul_length,mulGates_eq]; omega

theorem addSlots_range (d : ℕ) : Range (2*d) (2*d+addScratch d+d) (addSlots d) := by
  rw [addScratch_eq,addSlots]
  exact finish_range _ _ (add_range _ _ _ _) (by omega)

theorem mulSlots_range (d : ℕ) : Range (2*d) (2*d+mulScratch d+d) (mulSlots d) := by
  rw [mulScratch_eq,mulSlots]
  exact finish_range _ _ (mul_range _ _ _ _ _) (by omega)

def layout (s : ℕ) (x y z : Residue d) := frame s (.ofFin x) (.ofFin y) (.ofFin z)

theorem layout_frame (s : ℕ) (x y : Residue d) (v : BitVec d) :
    layout s x y v.toFin = frame s (BitVec.ofFin x) (BitVec.ofFin y) v := rfl

theorem addSlots_eq (x y z : Residue d) :
    exec (addSlots d) (layout (addScratch d) x y z) = layout (addScratch d) x y (addXor x y z) := by
  rw [addScratch_eq,addSlots,addXor_eq]
  have ok := finish_frame (s:=2*d) (x:=BitVec.ofFin x) (y:=BitVec.ofFin y)
    (z:=BitVec.ofFin z) (v:=BitVec.ofFin x + BitVec.ofFin y) (bus:=sums (2*d))
    (add_range (2*d) (line 0) (line d) d)
    (add_correct _ _ _ _ (.ofFin x) (.ofFin y) (inputA _ _ _ (.ofFin z))
      (inputB _ _ _ (.ofFin z)) (frame_clean _ _ _ (.ofFin z)))
  rw [← layout_frame _ x y (_ ^^^ _),BitVec.toFin_xor] at ok
  exact ok

theorem mulSlots_eq (x y z : Residue d) :
    exec (mulSlots d) (layout (mulScratch d) x y z) = layout (mulScratch d) x y (mulXor x y z) := by
  rw [mulScratch_eq,mulSlots,mulXor_eq]
  have ok := finish_frame (s:=3*(d*d)) (x:=BitVec.ofFin x) (y:=BitVec.ofFin y)
    (z:=BitVec.ofFin z) (v:=BitVec.ofFin x * BitVec.ofFin y) (bus:=prev (2*d) d d)
    (mul_range (2*d) d (line 0) (line d) d)
    (mul_correct _ _ _ _ (.ofFin x) (.ofFin y) (inputA _ _ _ (.ofFin z))
      (inputB _ _ _ (.ofFin z)) (frame_clean _ _ _ (.ofFin z)))
  rw [← layout_frame _ x y (_ ^^^ _),BitVec.toFin_xor] at ok
  exact ok

end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule

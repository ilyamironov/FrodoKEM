import UniformTape

/-! Assemble execution-order blocks into the parser's finite alphabet.
A reset and three unary offsets choose the work wires. Only header reads
and swaps carry non-default literal operands. -/
namespace Frodo.Security.SeedOnly.UniformGate.Assembler
open Frodo.KEM (Profile)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {w : ℕ}

structure Listing (p : Profile) (w : ℕ) where
  boot : List (Op p (w+1))
  probes : List (Segment p (w+1))
  tail : List (Op p (w+1))
  signal : Fin (w+1)

def size (L : Listing p w) :=
  L.boot.length + L.tail.length + (L.probes.map (fun a => a.size+1)).sum

def cell (a : Segment p (w+1)) : Assembly.Cell p (Register p (w+1)) :=
  ⟨block a.pre,block a.test,block a.post,probeBit p a.signal⟩

def script (L : Listing p w) : Assembly.Script p (Register p (w+1)) :=
  ⟨initial p _,block L.boot,L.probes.map cell,block L.tail,probeBit p L.signal⟩

def literal (tag : Tag) : Token p := (tag,(initial p 0).1,(initial p 0).1)

def move (i j k : Fin (w+1)) : List (Token p) :=
  literal .reset :: (List.replicate i.val (literal .incA) ++
    List.replicate j.val (literal .incB) ++ List.replicate k.val (literal .incC))

private theorem incA (s : Reader p w) (n : ℕ) :
    (List.replicate n (literal .incA)).foldl Reader.step s = {s with i := s.i+Fin.ofNat (w+1) n} := by
  induction n with
  | zero =>
    rw [List.replicate_zero,List.foldl_nil,show Fin.ofNat (w+1) 0 = 0 from rfl,add_zero]
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    have e : Fin.ofNat (w+1) (n+1) = Fin.ofNat (w+1) n + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Fin.val_ofNat,Nat.mod_add_mod]
      simp
    rw [e,← add_assoc]
    rfl

private theorem incB (s : Reader p w) (n : ℕ) :
    (List.replicate n (literal .incB)).foldl Reader.step s = {s with j := s.j+Fin.ofNat (w+1) n} := by
  induction n with
  | zero =>
    rw [List.replicate_zero,List.foldl_nil,show Fin.ofNat (w+1) 0 = 0 from rfl,add_zero]
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    have e : Fin.ofNat (w+1) (n+1) = Fin.ofNat (w+1) n + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Fin.val_ofNat,Nat.mod_add_mod]
      simp
    rw [e,← add_assoc]
    rfl

private theorem incC (s : Reader p w) (n : ℕ) :
    (List.replicate n (literal .incC)).foldl Reader.step s = {s with k := s.k+Fin.ofNat (w+1) n} := by
  induction n with
  | zero =>
    rw [List.replicate_zero,List.foldl_nil,show Fin.ofNat (w+1) 0 = 0 from rfl,add_zero]
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    have e : Fin.ofNat (w+1) (n+1) = Fin.ofNat (w+1) n + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Fin.val_ofNat,Nat.mod_add_mod]
      simp
    rw [e,← add_assoc]
    rfl

theorem read_move (s : Reader p w) (i j k : Fin (w+1)) :
    (move i j k).foldl Reader.step s = {s with i:=i,j:=j,k:=k} := by
  rw [move,List.foldl_cons,List.foldl_append,List.foldl_append,incA,incB,incC]
  simp [Reader.step,literal]

theorem move_le (p : Profile) (i j k : Fin (w+1)) :
    (move (p:=p) i j k).length ≤ 3*w+1 := by
  simp only [move,List.length_cons,List.length_append,List.length_replicate]
  omega

def issue (i j k : Fin (w+1)) (t : Token p) : List (Token p) :=
  move i j k ++ [t,literal .reset]

def instruction : Op p (w+1) → List (Token p)
  | .localGate (.x i) => issue i 0 0 (literal .flip)
  | .localGate (.cx i j) => issue i j 0 (literal .cx)
  | .localGate (.ccx i j k) => issue i j k (literal .ccx)
  | .localGate (.had i) => issue i 0 0 (literal .had)
  | .localGate (.t i) => issue i 0 0 (literal .t)
  | .localGate (.tdg i) => issue i 0 0 (literal .tdg)
  | .localGate (.read x i) => issue i 0 0 (.read,x,(initial p 0).1)
  | .localGate (.swap x y i) => issue i 0 0 (.swap,x,y)
  | .tap j i => issue i 0 0 (.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive none j i => issue i 0 0 (.poke,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | .drive (some k) j i => issue i 0 0 (.shear,ReplyPin.mask (initial p 0).1 k,ReplyPin.mask (initial p 0).1 j)
  | .shared => [literal .expand,literal .reset]
  | .privateHash => [literal .hash,literal .reset]

theorem instruction_le (g : Op p (w+1)) :
    (instruction g).length ≤ 3*w+3 := by
  have bound (i j k : Fin (w+1)) (t : Token p) : (issue i j k t).length ≤ 3*w+3 := by
    simp only [issue,List.length_append,List.length_cons,List.length_nil]
    have := move_le p i j k
    omega
  cases g with
  | shared | privateHash => simp [instruction]
  | localGate g => cases g <;> exact bound _ _ _ _
  | tap => exact bound _ _ _ _
  | drive s => cases s <;> exact bound _ _ _ _

def reset (s : Reader p w) : Reader p w := {s with i:=0,j:=0,k:=0}

private theorem add_reset (s : Reader p w) (g : Op p (w+1)) :
    reset (s.add g) = (reset s).add g := by
  unfold reset Reader.add
  dsimp only
  split <;> rfl

theorem read_instruction (s : Reader p w) (g : Op p (w+1)) :
    (instruction g).foldl Reader.step s = (reset s).add g := by
  cases g with
  | shared | privateHash => exact add_reset s _
  | tap =>
    rw [instruction,issue,List.foldl_append,read_move,List.foldl_cons,List.foldl_cons,List.foldl_nil]
    simp only [literal,Reader.step,ReplyPin.decode_mask]
    unfold Reader.add
    dsimp only [reset]
    split <;> rfl
  | drive src =>
    cases src <;> rw [instruction,issue,List.foldl_append,read_move,List.foldl_cons,
      List.foldl_cons,List.foldl_nil] <;> simp only [literal,Reader.step,ReplyPin.decode_mask] <;>
      unfold Reader.add <;> dsimp only [reset] <;> split <;> rfl
  | localGate g =>
    cases g <;> rw [instruction,issue,List.foldl_append,read_move,List.foldl_cons,
      List.foldl_cons,List.foldl_nil] <;> simp only [literal,Reader.step] <;>
      unfold Reader.add <;> dsimp only [reset] <;> split <;> rfl

def ins (gs : List (Op p (w+1))) : List (Token p) := gs.flatMap instruction

private def addAll (s : Reader p w) (gs : List (Op p (w+1))) : Reader p w :=
  match s.target with
  | 0 => {s with boot := gs.reverse ++ s.boot}
  | 1 => {s with pre := gs.reverse ++ s.pre}
  | 2 => {s with test := gs.reverse ++ s.test}
  | 3 => {s with post := gs.reverse ++ s.post}
  | 4 => {s with tail := gs.reverse ++ s.tail}

private theorem read_ins (s : Reader p w) (gs : List (Op p (w+1))) (h : reset s = s) :
    (ins gs).foldl Reader.step s = addAll s gs := by
  induction gs generalizing s with
  | nil =>
    unfold addAll
    split <;> rfl
  | cons g gs ih =>
    rw [ins,List.flatMap_cons,List.foldl_append,read_instruction,h]
    rw [← ins,ih _ (by rw [add_reset,h])]
    unfold Reader.add
    split <;> rename_i _ htarget <;> simp [addAll,htarget,List.reverse_cons]

theorem ins_le (gs : List (Op p (w+1))) : (ins gs).length ≤ (3*w+3)*gs.length := by
  induction gs with
  | nil => simp [ins]
  | cons g gs ih =>
    rw [ins,List.flatMap_cons,List.length_append,← ins,List.length_cons,Nat.mul_succ]
    have := instruction_le g
    omega

def segment (a : Segment p (w+1)) : List (Token p) :=
  [literal .reset,literal .pre] ++ ins a.pre ++ [literal .test] ++ ins a.test ++
    [literal .post] ++ ins a.post ++ move a.signal 0 0 ++ [literal .close]

def saved (a : Segment p (w+1)) : Segment p (w+1) :=
  ⟨a.pre.reverse,a.test.reverse,a.post.reverse,a.signal⟩

private def state (bs : List (Op p (w+1))) (ps : List (Segment p (w+1)))
    (i : Fin (w+1)) (t : Fin 5) : Reader p w :=
  {i:=i,target:=t,boot:=bs,probes:=ps}

private theorem read_segment (bs : List (Op p (w+1))) (ps : List (Segment p (w+1)))
    (i : Fin (w+1)) (t : Fin 5) (a : Segment p (w+1)) :
    (segment a).foldl Reader.step (state bs ps i t) = state bs (saved a :: ps) a.signal 3 := by
  simp only [segment,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [read_ins _ a.pre rfl,read_ins _ a.test rfl,read_ins _ a.post rfl,read_move]
  simp [Reader.step,literal,state,addAll,Reader.close,saved]

def segments (as : List (Segment p (w+1))) : List (Token p) :=
  as.flatMap segment ++ [literal .reset,literal .tail]

private theorem read_segments (bs : List (Op p (w+1))) (ps : List (Segment p (w+1)))
    (i : Fin (w+1)) (t : Fin 5) (as : List (Segment p (w+1))) :
    (segments as).foldl Reader.step (state bs ps i t) = state bs ((as.map saved).reverse ++ ps) 0 4 := by
  induction as generalizing i t ps with
  | nil => rfl
  | cons a as ih =>
    rw [segments,List.flatMap_cons,List.append_assoc,List.foldl_append,read_segment,
      ← segments,ih]
    simp [List.reverse_cons]

def emit (L : Listing p w) : List (Token p) :=
  [literal .boot] ++ ins L.boot ++ segments L.probes ++ ins L.tail ++ move L.signal 0 0

private theorem saved_emit (a : Segment p (w+1)) : (saved a).emit = cell a := by
  simp [saved,Segment.emit,cell]

theorem parse_emit (L : Listing p w) : parse w (emit L) = script L := by
  simp only [parse,emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [read_ins _ L.boot rfl]
  have boot : addAll (Reader.step ({} : Reader p w) (literal .boot)) L.boot =
      state L.boot.reverse [] 0 0 := by simp [addAll,Reader.step,literal,state]
  rw [boot,read_segments,read_ins _ L.tail rfl,read_move]
  simp [Reader.script,addAll,state,script,List.map_map,Function.comp_def,saved_emit]

private theorem block_le (gs : List (Op p (w+1))) :
    (ins gs).length ≤ (3*w+6)*gs.length :=
  (ins_le gs).trans (Nat.mul_le_mul_right _ (by omega))

theorem segment_le (a : Segment p (w+1)) :
    (segment a).length ≤ (3*w+6)*(a.size+1) := by
  have := block_le a.pre
  have := block_le a.test
  have := block_le a.post
  have := move_le p a.signal 0 0
  simp only [segment,List.length_append,List.length_cons,List.length_nil,Segment.size]
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
  omega

theorem segments_le (as : List (Segment p (w+1))) :
    (segments as).length ≤ (3*w+6)*(as.map (fun a => a.size+1)).sum + 2 := by
  induction as with
  | nil => simp [segments]
  | cons a as ih =>
    rw [segments,List.flatMap_cons,List.append_assoc,← segments,List.length_append,List.map_cons,
      List.sum_cons,Nat.mul_add]
    have := segment_le a
    omega

theorem emit_le (L : Listing p w) : (emit L).length ≤ (3*w+6)*(size L+1) := by
  have := block_le L.boot
  have := block_le L.tail
  have := move_le p L.signal 0 0
  have := segments_le L.probes
  simp only [emit,List.length_append,List.length_cons,List.length_nil,size]
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
  omega

open Simulation

theorem emit_poly {profiles : ℕ → Profile} {width : ℕ → ℕ}
    (L : ∀ n, Listing (profiles n) (width n)) (hw : Poly width)
    (hs : Poly fun n => size (L n)) : Poly (fun n => (emit (L n)).length) :=
  ((((Poly.const 3).mul hw).add (Poly.const 6)).mul (hs.add (Poly.const 1))).of_le
    fun n => emit_le (L n)

end
end Frodo.Security.SeedOnly.UniformGate.Assembler

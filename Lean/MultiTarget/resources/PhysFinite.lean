import PhysPrinter
import UniformInput

/-! Finite-control generation for a fixed public input format and a fixed
finite family of output streams. The machine skips the unary size prefix,
reads the public bits and prints the corresponding stream one token at a
time. Its finite control can be exponentially large in the format widths.
This construction gives no uniform bound as those widths vary. -/

namespace Frodo.Security.SeedOnly.UniformGate.Physical.Printer
open Simulation UniformCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 420000

variable {X α : Type} [Finite X] [Fintype α] {N K : ℕ}

private abbrev Word (α : Type) (K : ℕ) := {l : List α // l.length ≤ K}

private theorem wordFinite (α : Type) [Fintype α] (K : ℕ) : Finite (Word α K) := by
  let store : Word α K → Σ n : Fin (K+1), List.Vector α n.val :=
    fun l => ⟨⟨l.val.length,Nat.lt_succ_of_le l.property⟩,⟨l.val,rfl⟩⟩
  apply Finite.of_injective store
  intro a b h
  exact Subtype.ext (congrArg (fun x : Σ n : Fin (K+1), List.Vector α n.val => x.2.val) h)

private abbrev Phase (α : Type) (N K : ℕ) := Option (Word Bool N ⊕ Word α K)

@[instance_reducible] private def control (α : Type) [Fintype α] (N K : ℕ) : Fintype (Phase α N K) :=
  letI := wordFinite Bool N
  letI := wordFinite α K
  Fintype.ofFinite _

private def code (α : Type) [Fintype α] (N K : ℕ) :=
  @Fintype.equivFin (Phase α N K) (control α N K)

private abbrev states (α : Type) [Fintype α] (N K : ℕ) :=
  @Fintype.card (Phase α N K) (control α N K)

private def stepTable (lookup : List Bool → Word α K) : Phase α N K → Option Bool → Action (states α N K) α
  | none, some true => ⟨some (code α N K none),.right,.stay,none,none⟩
  | none, _ => ⟨some (code α N K (.some (.inl ⟨[],Nat.zero_le _⟩))),.right,.stay,none,none⟩
  | some (.inl w), some b =>
    if h : (w.val ++ [b]).length ≤ N then
      ⟨some (code α N K (.some (.inl ⟨w.val ++ [b],h⟩))),.right,.stay,none,none⟩
    else ⟨none,.stay,.stay,none,none⟩
  | some (.inl w), none => ⟨some (code α N K (.some (.inr (lookup w.val)))),.stay,.stay,none,none⟩
  | some (.inr ⟨a::xs,h⟩), _ =>
    ⟨some (code α N K (.some (.inr ⟨xs, Nat.le_trans (Nat.le_succ _) h⟩))),.stay,.stay,none,some a⟩
  | some (.inr ⟨[],_⟩), _ => ⟨none,.stay,.stay,none,none⟩

private abbrev reader (N : ℕ) (lookup : List Bool → Word α K) : Machine α where
  states := states α N K
  start := code α N K none
  delta i b _ := stepTable lookup ((code α N K).symm i) b

private def cfg (s : Phase α N K) (l : List (Option Bool)) (bits : List Bool) (ys : List α) :
    Config (states α N K) α :=
  ⟨some (code α N K s),{Tape.load bits with left := l},Tape.blank,ys⟩

private theorem printRun (lookup : List Bool → Word α K) (l : List (Option Bool))
    (xs ys : List α) (h : xs.length ≤ K) :
    let c := (reader N lookup).fromConfig (xs.length+1)
      (cfg (some (.inr ⟨xs,h⟩)) l [] ys)
    c.state = none ∧ c.output = ys.reverse ++ xs := by
  induction xs generalizing ys with
  | nil =>
    simp [Machine.fromConfig,Machine.step,cfg,reader,stepTable,Config.output]
  | cons a xs ih =>
    have eq : (reader N lookup).step (cfg (some (.inr ⟨a::xs,h⟩)) l [] ys) =
        cfg (N:=N) (some (.inr ⟨xs,Nat.le_trans (Nat.le_succ _) h⟩)) l [] (a::ys) := by
      simp [Machine.step,cfg,reader,stepTable,Tape.move,Tape.blank]
    rw [List.length_cons,Machine.fromConfig,eq]
    simpa using ih (a::ys) (Nat.le_trans (Nat.le_succ _) h)


private theorem readRun (lookup : List Bool → Word α K) (l : List (Option Bool))
    (left rest : List Bool) (h : (left ++ rest).length ≤ N) :
    let xs := lookup (left ++ rest)
    let c := (reader N lookup).fromConfig (rest.length + (xs.val.length+2))
      (cfg (some (.inl ⟨left,by rw [List.length_append] at h; omega⟩)) l rest [])
    c.state = none ∧ c.output = xs.val := by
  induction rest generalizing left l with
  | nil =>
    have ok : left.length ≤ N := by simpa using h
    have eq : (reader N lookup).step (cfg (some (.inl ⟨left,ok⟩)) l [] []) =
        cfg (N:=N) (some (.inr (lookup left))) l [] [] := by
      simp [Machine.step,cfg,reader,stepTable,Tape.move,Tape.load,Tape.blank]
    simp only [List.length_nil,List.append_nil,Nat.zero_add] at *
    rw [show (lookup left).val.length + 2 = ((lookup left).val.length+1)+1 by omega]
    rw [Machine.fromConfig,eq]
    simpa using printRun (N:=N) lookup l _ [] (lookup left).property
  | cons b rest ih =>
    have fit : left.length ≤ N := by simp at h; omega
    have ok : (left++[b]).length ≤ N := by simp at h ⊢; omega
    have eq : (reader N lookup).step (cfg (some (.inl ⟨left,fit⟩)) l (b::rest) []) =
        cfg (N:=N) (K:=K) (some (.inl ⟨left++[b],ok⟩)) (some b::l) rest [] := by
      cases rest <;> simp only [Machine.step,cfg,reader,Equiv.symm_apply_apply,stepTable,
        dite_eq_left ok,Tape.load,Tape.move,Tape.blank,List.map_cons,List.map_nil] <;> rfl
    simp only [List.length_cons,Nat.succ_add]
    rw [Machine.fromConfig,eq]
    simpa using ih (some b::l) (left++[b]) (by simpa using h)

private theorem skipRun (lookup : List Bool → Word α K) (n : ℕ) (l : List (Option Bool))
    (bits : List Bool) (h : bits.length ≤ N) :
    let xs := lookup bits
    let c := (reader N lookup).fromConfig (n + (bits.length + (xs.val.length+2)) + 1)
      (cfg none l (List.replicate n true ++ false :: bits) [])
    c.state = none ∧ c.output = xs.val := by
  induction n generalizing l with
  | zero =>
    have eq : (reader N lookup).step (cfg none l (false::bits) []) =
        cfg (N:=N) (K:=K) (some (.inl ⟨[],Nat.zero_le _⟩)) (some false::l) bits [] := by
      cases bits <;> simp [Machine.step,cfg,reader,stepTable,Tape.load,Tape.move,Tape.blank]
    simp only [List.replicate_zero,List.nil_append,Nat.zero_add]
    rw [Machine.fromConfig,eq]
    exact readRun lookup _ [] bits h
  | succ n ih =>
    have eq : (reader N lookup).step (cfg none l (List.replicate (n+1) true ++ false::bits) []) =
        cfg (N:=N) (K:=K) none (some true::l) (List.replicate n true ++ false::bits) [] := by
      cases n <;> simp [Machine.step,cfg,reader,stepTable,Tape.load,Tape.move,Tape.blank,List.replicate_succ]
    dsimp only
    rw [Machine.fromConfig,eq,Nat.succ_add]
    exact ih _


def greatest (out : X → List α) :=
  letI := Fintype.ofFinite X
  Finset.univ.sup fun x => (out x).length

theorem length_le_greatest (out : X → List α) (x : X) :
    (out x).length ≤ greatest out := by
  let _ := Fintype.ofFinite X
  exact Finset.le_sup (f:=fun y => (out y).length) (Finset.mem_univ x)

private def fetch (enc : X → List Bool) (out : X → List α) (bits : List Bool) : Word α (greatest out) :=
  if h : ∃ x, enc x = bits then
    ⟨out h.choose,length_le_greatest out h.choose⟩
  else ⟨[],Nat.zero_le _⟩

private theorem fetch_exact (enc : X → List Bool) (out : X → List α) (inj : Function.Injective enc)
    (x : X) : (fetch enc out (enc x)).val = out x := by
  have h : ∃ y, enc y = enc x := ⟨x,rfl⟩
  simp only [fetch,dite_eq_left h,inj h.choose_spec]

/-- A single machine for all unary sizes, with the bit format and the
public input space fixed. Its control contains the output table. -/
def byInput (enc : X → List Bool) (out : X → List α) (length : ∀ x, (enc x).length = N)
    (inj : Function.Injective enc) : Uniform (X:=fun _ => X) (fun _ => enc) (fun _ => out) where
  machine := reader N (fetch enc out)
  time n := n + (N + greatest out + 3)
  polynomial := Poly.size.add (Poly.const _)
  generates n x := by
    have h := skipRun (fetch enc out) n [] (enc x) (length x).le
    have initial : cfg (N:=N) (K:=greatest out) (α:=α) none []
        (List.replicate n true ++ false :: enc x) [] =
        (reader N (fetch enc out)).init n (enc x) := by
      cases n <;> simp [cfg,Machine.init,reader,List.replicate_succ,Tape.load]
    dsimp only at h
    rw [initial,fetch_exact enc out inj,length] at h
    let t := n + (N + ((out x).length+2)) + 1
    have exactTime : (reader N (fetch enc out)).emits n (enc x) t (out x) := h
    have le : t ≤ n + (N + greatest out + 3) := by
      have := length_le_greatest out x
      unfold t; omega
    exact (Nat.add_sub_of_le le) ▸
      (reader N (fetch enc out)).emits_more exactTime (n + (N + greatest out + 3) - t)


/-- Copy the unary size, then append a fixed number of ones at the delimiter. -/
private abbrev addSize (k : ℕ) : Machine Bool where
  states := k+1
  start := ⟨k,Nat.lt_succ_self k⟩
  delta i b _ :=
    if b = some true then ⟨some i,.right,.stay,none,some true⟩
    else if i.val = 0 then ⟨none,.stay,.stay,none,none⟩
    else ⟨some ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,.stay,.stay,none,some true⟩

private def countCfg (i : Fin (K+1)) (n : ℕ) (l : List (Option Bool)) (ys : List Bool) :
    Config (K+1) Bool :=
  ⟨some i,{Tape.load (List.replicate n true ++ [false]) with left := l},Tape.blank,ys⟩

private theorem countTail (i : ℕ) (h : i ≤ K) (l : List (Option Bool)) (ys : List Bool) :
    let c := (addSize K).fromConfig (i+1) (countCfg ⟨i,Nat.lt_succ_of_le h⟩ 0 l ys)
    c.state = none ∧ c.output = ys.reverse ++ List.replicate i true := by
  induction i generalizing ys with
  | zero =>
    simp [Machine.fromConfig,Machine.step,countCfg,addSize,Tape.load,Config.output]
  | succ i ih =>
    have hi : i ≤ K := by omega
    have eq : (addSize K).step (countCfg ⟨i+1,Nat.lt_succ_of_le h⟩ 0 l ys) =
        countCfg (K:=K) ⟨i,Nat.lt_succ_of_le hi⟩ 0 l (true::ys) := by
      simp [Machine.step,countCfg,addSize,Tape.load,Tape.move,Tape.blank]
    rw [Machine.fromConfig,eq]
    simpa [List.replicate_succ] using ih hi (true::ys)

private theorem countRun (n k : ℕ) (l : List (Option Bool)) (ys : List Bool) :
    let c := (addSize k).fromConfig (n+k+1) (countCfg (addSize k).start n l ys)
    c.state = none ∧ c.output = ys.reverse ++ List.replicate (n+k) true := by
  induction n generalizing l ys with
  | zero =>
    rw [Nat.zero_add]
    exact countTail k le_rfl l ys
  | succ n ih =>
    have eq : (addSize k).step (countCfg (addSize k).start (n+1) l ys) =
        countCfg (addSize k).start n (some true::l) (true::ys) := by
      cases n <;> simp [Machine.step,countCfg,addSize,Tape.load,Tape.move,Tape.blank,List.replicate_succ]
    rw [Machine.fromConfig,eq,Nat.succ_add]
    simpa [List.replicate_succ] using ih (some true::l) (true::ys)

def unaryOffset (k : ℕ) : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (n+k) true) where
  machine := addSize k
  time n := n+k+1
  polynomial := (Poly.size.add (Poly.const k)).add (Poly.const 1)
  generates n _ := by
    have init : countCfg (addSize k).start n [] [] = (addSize k).init n [] := by
      cases n <;> simp [countCfg,Machine.init,Tape.load,List.replicate_succ]
    simpa [Machine.emits,Machine.run,init] using countRun n k [] []

def byInputBound (enc : X → List Bool) (out : X → List α) (length : ∀ x, (enc x).length = N)
    (inj : Function.Injective enc) : Uniform (fun _ (_ : Unit) => [])
      (fun n _ => List.replicate ((byInput enc out length inj).time n) true) :=
  unaryOffset (N + greatest out + 3)

end
end Frodo.Security.SeedOnly.UniformGate.Physical.Printer

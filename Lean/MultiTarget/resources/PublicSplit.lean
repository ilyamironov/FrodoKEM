import PublicGenBinary

/-! The standalone blocks are self-delimiting at token boundaries. The
only tail tag is in the trailer. Header payloads may contain arbitrary
bit patterns, so the scanner always advances by a full token. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.Split
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open Assembler (literal move issue instruction ins)
open MatrixOracle.Demand.Binary (stride token token_size token_injective encode divide divide_eq)
open private Binary.framed from PublicGenBinary
noncomputable section
set_option maxRecDepth 8800
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

def Good (p : Profile) (b : List Bool) : Prop :=
  ∃ (w : ℕ) (xs : List (Op p w)), 0 < w ∧ b = SynthReader.bits xs

private theorem no_tail (g : Op p (w+1)) : literal .tail ∉ instruction g := by
  have issued (i j k : Fin (w+1)) (t : Token p) (ht : t.1 ≠ .tail) :
      literal .tail ∉ issue i j k t := by
    simp [issue,move,List.mem_replicate,literal]
    exact fun h => ht (congrArg Prod.fst h.symm)
  cases g with
  | localGate g => cases g <;> exact issued _ _ _ _ (by simp [literal])
  | tap => exact issued _ _ _ _ (by simp)
  | drive s => cases s <;> exact issued _ _ _ _ (by simp)
  | shared | privateHash => simp [instruction,literal]

private def stop (p : Profile) : List Bool :=
  token (p:=p) (literal .tail) ++ token (p:=p) (literal .reset)

private theorem framing (xs : List (Op p w)) (hw : 0 < w) :
    ∃ ts : List (Token p), literal .tail ∉ ts ∧ SynthReader.bits xs = encode ts ++ stop p := by
  cases w with
  | zero => omega
  | succ w =>
    refine ⟨[literal .boot] ++ ins xs ++ [literal .reset],?_,?_⟩
    · have h : literal .tail ∉ ins xs := fun e => by
        obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp e
        exact no_tail g hg
      simp only [List.mem_append,List.mem_singleton]
      simp [literal] at h ⊢; exact h
    · rw [← Binary.framed]
      simp only [encode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc,stop]

/-- The meter charges eight passes over each consumed bit for dividing
records, comparing literals, reassembling output and control overhead. -/
def scan (p : Profile) (bs : List Bool) : (List Bool × List Bool) × ℕ :=
  if bs = [] then (([],[]),0) else
    let head := divide (stride p) bs
    let rest := divide (stride p) head.2
    if head.1 = token (p:=p) (literal .tail) ∧ rest.1 = token (p:=p) (literal .reset) then
      ((head.1 ++ rest.1,rest.2),8*(stride p+stride p))
    else
      let more := scan p head.2
      ((head.1 ++ more.1.1,more.1.2),8*stride p+more.2)
termination_by bs.length
decreasing_by
  simp only [divide,List.length_drop,stride]
  have : 0 < bs.length := List.length_pos_iff.mpr (by assumption)
  omega

def cut (p : Profile) (bs : List Bool) : List Bool × List Bool := (scan p bs).1

private theorem nonempty (t : Token p) (s : List Bool) : token t ++ s ≠ [] := by
  intro h
  have e := congrArg List.length h
  rw [List.length_append,token_size,List.length_nil] at e
  omega

private theorem scan_eq (ts : List (Token p)) (h : literal .tail ∉ ts) (tail : List Bool) :
    scan p ((encode ts ++ stop p) ++ tail) =
      ((encode ts ++ stop p,tail),8*(encode ts ++ stop p).length) := by
  induction ts with
  | nil =>
    have a : (token (p:=p) (literal .tail)).length = stride p := token_size _
    have b : (token (p:=p) (literal .reset)).length = stride p := token_size _
    simp only [encode,List.flatMap_nil,List.nil_append,stop,List.append_assoc]
    rw [scan,ite_eq_right (nonempty _ _),divide_eq a]
    simp only [divide_eq b,ite_true,and_self,List.length_append,a,b]
  | cons t ts ih =>
    have ne : token t ≠ token (p:=p) (literal .tail) :=
      fun e => h (List.mem_cons.mpr (.inl (token_injective e).symm))
    have eq := ih (fun e => h (List.mem_cons.mpr (.inr e)))
    have a : (token t).length = stride p := token_size _
    rw [show encode (t::ts) = token t ++ encode ts from List.flatMap_cons,
      List.append_assoc,List.append_assoc,scan,ite_eq_right (nonempty _ _),divide_eq a]
    simp only [List.append_assoc] at eq
    simp only [ne,false_and,ite_false,eq,List.append_assoc,List.length_append,a,Nat.mul_add]

theorem scan_bits (xs : List (Op p w)) (hw : 0 < w) (tail : List Bool) :
    scan p (SynthReader.bits xs ++ tail) =
      ((SynthReader.bits xs,tail),8*(SynthReader.bits xs).length) := by
  obtain ⟨ts,h,e⟩ := framing xs hw
  rw [e]
  exact scan_eq ts h tail

theorem cut_bits (xs : List (Op p w)) (hw : 0 < w) (tail : List Bool) :
    cut p (SynthReader.bits xs ++ tail) = (SynthReader.bits xs,tail) := by
  rw [cut,scan_bits xs hw]


theorem cut_good {b : List Bool} (h : Good p b) (tail : List Bool) :
    cut p (b ++ tail) = (b,tail) := by
  obtain ⟨w,xs,hw,rfl⟩ := h
  exact cut_bits xs hw tail

def consume (p : Profile) : ℕ → List Bool → List (List Bool) × List Bool × ℕ
  | 0, bs => ([],bs,0)
  | n+1, bs =>
    let part := scan p bs
    let rest := consume p n part.1.2
    (part.1.1 :: rest.1,rest.2.1,part.2+rest.2.2+1)

def split (p : Profile) (n : ℕ) (bs : List Bool) : List (List Bool) := (consume p n bs).1
def time (p : Profile) (n : ℕ) (bs : List Bool) : ℕ := (consume p n bs).2.2

theorem split_succ (p : Profile) (n : ℕ) (bs : List Bool) :
    split p (n+1) bs = (cut p bs).1 :: split p n (cut p bs).2 := rfl

theorem consume_eq (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) (tail : List Bool) :
    consume p xs.length (xs.flatten ++ tail) = (xs,tail,8*xs.flatten.length+xs.length) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hs := ih (fun c hc => h c (List.mem_cons.mpr (.inr hc)))
    obtain ⟨w,ops,hw,rfl⟩ := h b List.mem_cons_self
    rw [List.length_cons,List.flatten_cons,List.append_assoc,consume,scan_bits ops hw]
    simp only [hs,List.length_append,Nat.mul_add,Nat.add_assoc]

theorem split_prefix (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) (tail : List Bool) :
    split p xs.length (xs.flatten ++ tail) = xs := by
  rw [split,consume_eq xs h]

theorem split_eq (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) :
    split p xs.length xs.flatten = xs := by
  simpa only [List.append_nil] using split_prefix xs h []

theorem time_eq (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) :
    time p xs.length xs.flatten = 8*xs.flatten.length+xs.length := by
  have ht := consume_eq xs h []
  rw [List.append_nil] at ht
  rw [time,ht]

theorem length_le (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) :
    xs.length ≤ xs.flatten.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hs := ih (fun c hc => h c (List.mem_cons.mpr (.inr hc)))
    obtain ⟨w,ops,hw,rfl⟩ := h x List.mem_cons_self
    obtain ⟨ts,_,e⟩ := framing ops hw
    rw [List.length_cons,List.flatten_cons,List.length_append,e,List.length_append,stop,
      List.length_append,token_size,token_size]
    omega

theorem time_le (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) :
    time p xs.length xs.flatten ≤ 9*xs.flatten.length := by
  rw [time_eq xs h]
  have := length_le xs h
  omega

/-- Storage for the recovered payloads with one delimiter per row. -/
theorem output_space (xs : List (List Bool)) (h : ∀ b ∈ xs, Good p b) :
    let ys := split p xs.length xs.flatten
    ys.flatten.length + ys.length ≤ 2*xs.flatten.length := by
  dsimp only
  rw [split_eq xs h]
  have := length_le xs h
  omega

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.Split

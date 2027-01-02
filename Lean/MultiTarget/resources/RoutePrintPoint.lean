import RoutePrintFamily
import RoutePrintFrame

/-! Specialization at a single index. A bounded finite buffer stores both
the unary size and the packet. The transducer flushes the table entry on
the end marker, including for an empty packet. Every other index gives an
empty stream. The table, control size and clock constants depend on the
chosen index. This is a pointwise construction. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Point
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open MatrixOracle (Packet serial)

section Buffer
variable {α : Type}

/-- Overflow is permanent. Dropping a long suffix would allow a different
format to masquerade as the chosen one. -/
abbrev Buffer (k : ℕ) := Option {bs : List Bool // bs.length ≤ k}

def finiteBuffer (k : ℕ) : Fintype (Buffer k) := by
  let store : {bs : List Bool // bs.length ≤ k} → Σ n : Fin (k+1), List.Vector Bool n.val :=
    fun l => ⟨⟨l.val.length,Nat.lt_succ_of_le l.property⟩,⟨l.val,rfl⟩⟩
  have inj : Function.Injective store := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : Σ n : Fin (k+1), List.Vector Bool n.val => t.2.val) h)
  letI := Fintype.ofInjective store inj
  exact inferInstanceAs (Fintype (Option _))

def save (k : ℕ) (bs : List Bool) : Buffer k :=
  if h : bs.length ≤ k then some ⟨bs,h⟩ else none

def add {k : ℕ} (s : Buffer k) (b : Bool) : Buffer k :=
  s.bind (fun t => save k (t.val ++ [b]))

theorem add_save (k : ℕ) (bs : List Bool) (b : Bool) :
    add (save k bs) b = save k (bs ++ [b]) := by
  by_cases h : bs.length ≤ k
  · rw [add,save,dite_eq_left h]; rfl
  · have no : ¬(bs ++ [b]).length ≤ k := by simp; omega
    rw [add,save,dite_eq_right h,save,dite_eq_right no]; rfl

def finish {k : ℕ} (f : List Bool → List α) (s : Buffer k) := s.elim [] (fun t => f t.val)

def reader (k : ℕ) (f : List Bool → List α) : Transducer (Buffer k) (Bool ⊕ Bool) α :=
  letI := finiteBuffer k
  Transducer.finite (save k [])
    (fun s e => match e with | .inl b => add s b | .inr _ => s)
    (fun s e => match e with | .inr true => finish f s | _ => [])

theorem scan (k : ℕ) (f : List Bool → List α) (l bs : List Bool) :
    (reader k f).stream (save k l) (bs.map Sum.inl ++ [Sum.inr true]) =
      finish f (save k (l ++ bs)) := by
  induction bs generalizing l with
  | nil =>
    rw [List.map_nil,List.nil_append,Transducer.stream,Transducer.stream,List.append_nil,
      List.append_nil]
    rfl
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append,Transducer.stream]
    change (reader k f).stream (add (save k l) b) _ = _
    rw [add_save,ih,List.append_assoc,List.singleton_append]

theorem framed (k : ℕ) (f : List Bool → List α) (bs : List Bool) :
    (reader k f).stream (reader k f).start (Frame.framed bs) = finish f (save k bs) :=
  scan k f [] bs

end Buffer

def raw (n : ℕ) (bs : List Bool) := List.replicate n true ++ false :: bs

def generate : Gen raw :=
  let unary := (Gen.fixed [true]).repeatSize
  let bits := Gen.flatMap (fun b => [b])
  (unary.append ((Gen.fixed [false]).append bits)).congr
    (by intro n bs; simp [raw,copies_single])

theorem raw_disjoint {n i : ℕ} {bs xs : List Bool} (h : raw n bs = raw i xs) : n = i := by
  induction n generalizing i with
  | zero => cases i <;> simp [raw,List.replicate_succ] at h ⊢
  | succ n ih =>
    cases i with
    | zero => simp [raw,List.replicate_succ] at h
    | succ i =>
      rw [raw,raw,List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
        List.cons.injEq] at h
      exact congrArg Nat.succ (ih h.2)

variable {p : Profile} {u c : ℕ → ℕ} (sz : Sizes u c) (i : ℕ)
    (emit : Packet p (u i) (c i) → List (Token p))

def limit (p : Profile) (u c : ℕ → ℕ) (i : ℕ) :=
  i + (inputSize p (u i) (c i) + u i * (p.n*(p.n*p.d)) + 1)

def table : List Bool → List (Token p) :=
  Function.extend (fun z => raw i (serial true z)) emit (fun _ => [])

def print : Σ words : (∀ n, Packet p (u n) (c n) → List (Token p)),
    Uniform (fun _ => serial true) words :=
  let k := limit p u c i
  letI := finiteBuffer k
  let m := generate.uniform (fun n => @serial p (u n) (c n) true)
    (fun n => inputSize p (u n) (c n) + u n * (p.n*(p.n*p.d)))
    ((inputSize_poly p sz.polynomial.1 sz.polynomial.2).add (sz.polynomial.1.mul (Poly.const _)))
    (fun _ z => MatrixOracle.serial_exact true z)
  let v := m.frame.transduce (reader k (table (u:=u) (c:=c) i emit))
  ⟨fun n z => finish (table (u:=u) (c:=c) i emit) (save k (raw n (serial true z))),
    v.machine,v.time,v.polynomial,fun n z => by rw [← framed]; exact v.generates n z⟩

theorem at_index (z : Packet p (u i) (c i)) : (print sz i emit).1 i z = emit z := by
  have len : (raw i (serial true z)).length ≤ limit p u c i := by
    simp [raw,limit,MatrixOracle.serial_exact]
  have inj : Function.Injective (fun y : Packet p (u i) (c i) => raw i (serial true y)) := by
    intro x y h
    apply MatrixOracle.serial_injective
    simpa [raw] using h
  change finish (table (u:=u) (c:=c) i emit) (save (limit p u c i) (raw i (serial true z))) = _
  rw [save,dite_eq_left len]
  exact inj.extend_apply emit (fun _ => []) z

theorem off_index {n : ℕ} (hne : n ≠ i) (z : Packet p (u n) (c n)) :
    (print sz i emit).1 n z = [] := by
  have no : ¬∃ y : Packet p (u i) (c i), raw i (serial true y) = raw n (serial true z) := by
    rintro ⟨y,h⟩
    exact hne (raw_disjoint h).symm
  change finish (table (u:=u) (c:=c) i emit) (save (limit p u c i) (raw n (serial true z))) = _
  unfold save
  split
  · exact Function.extend_apply' emit (fun _ => []) _ no
  · rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Point

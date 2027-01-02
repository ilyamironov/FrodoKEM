import BitAlphabet

/-! Binary representation of the assembled tape. Every token has the same
length. In particular the private address field of a public-key request
is a direct copy of the public bytes, followed by a delimiter and zeros. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Assembly Fetch RewindAmplify Figure5LimitedEncoding
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private PrivateCoins.short from FiniteCoins
variable {p : Profile}

def tag (op : Tag) := List.ofFn (fun i => decide ((Fintype.equivFin Tag) op = i))

def shared (p : Profile) := pair (publicAddr p) (Function.Embedding.refl (Bits (rowBits p)))

def header (r : Header p) :=
  List.ofFn (shared p r.1) ++ (List.ofFn (privateAddr p r.2.1) ++ List.ofFn r.2.2)

def token (t : Token p) := tag t.1 ++ (header t.2.1 ++ header t.2.2)

def encode (ts : List (Token p)) := ts.flatMap token

theorem header_size (r : Header p) : (header r).length = portWidth p := by
  simp only [header,List.length_append,List.length_ofFn,portWidth]

theorem token_size (t : Token p) : (token t).length = 23+2*portWidth p := by
  simp only [token,tag,List.length_append,List.length_ofFn,header_size,
    show Fintype.card Tag = 23 by decide,two_mul]

theorem encoded_size (ts : List (Token p)) :
    (encode ts).length = ts.length * (23+2*portWidth p) := by
  induction ts with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode,List.flatMap_cons,List.length_append,token_size,← encode,ih,
      List.length_cons,Nat.add_mul xs.length,one_mul,Nat.add_comm]

theorem header_injective : Function.Injective (header (p:=p)) := by
  intro x y h
  obtain ⟨l,r⟩ := List.append_inj h (by simp)
  obtain ⟨a,b⟩ := List.append_inj r (by simp)
  exact Prod.ext ((shared p).injective (List.ofFn_injective l))
    (Prod.ext ((privateAddr p).injective (List.ofFn_injective a)) (List.ofFn_injective b))

theorem token_injective : Function.Injective (token (p:=p)) := by
  intro x y h
  obtain ⟨a,b⟩ := List.append_inj h (by simp [tag])
  obtain ⟨l,r⟩ := List.append_inj b (by simp [header_size])
  refine Prod.ext ?_ (Prod.ext (header_injective l) (header_injective r))
  have same := congrFun (List.ofFn_injective a) ((Fintype.equivFin Tag) y.1)
  simpa using same

theorem injective : Function.Injective (encode (p:=p)) := by
  intro xs ys eq
  have he := congrArg List.length eq
  rw [encoded_size,encoded_size] at he
  have hl := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 23+2*portWidth p) he
  clear he
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons v vs ih =>
    cases ys with
    | nil => simp at hl
    | cons w ws =>
      rw [encode,encode,List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨e,f⟩ := List.append_inj eq (by simp [token_size])
      exact congrArg₂ List.cons (token_injective e) (ih f (Nat.succ.inj hl))

def key (v : Pub p) := (Figure5Profile.wire p).pk v
abbrev keyWidth (p : Profile) := 8*p.pkBytes

theorem key_length (v : Pub p) : (key v).length = keyWidth p := Figure5Wire.field_length _

theorem key_positive (p : Profile) : 0 < keyWidth p := by
  unfold keyWidth Profile.pkBytes
  omega

def trailer (p : Profile) :=
  List.ofFn (fun i : Fin (bits p - keyWidth p) => decide (i.val = 0))

theorem key_wires (v : Pub p) :
    List.ofFn (privateAddr p (.inl v)) = key v ++ trailer p := by
  have hs : (key v).length < bits p := PrivateCoins.short p (.inl v)
  have vk := key_length v
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,trailer]
    omega
  intro i hi hj
  rw [List.getElem_ofFn]
  change pad (key v) i = _
  by_cases h : i < (key v).length
  · rw [pad,dite_eq_left h,List.getElem_append_left h]
  · rw [pad,dite_eq_right h,List.getElem_append_right (Nat.le_of_not_lt h)]
    simp only [trailer,List.getElem_ofFn]
    exact decide_eq_decide.mpr (by omega)

def left (p : Profile) :=
  tag .swap ++ (header (initial p 0).1 ++ List.ofFn (shared p (initial p 0).1.1))
def right (p : Profile) := trailer p ++ List.ofFn (fun _ : Fin (p.secBytes*8) => false)

theorem token_wires (v : Pub p) : token (keyToken v) = left p ++ key v ++ right p := by
  change tag .swap ++ (header (initial p 0).1 ++
    (List.ofFn (shared p (initial p 0).1.1) ++
      (List.ofFn (privateAddr p (.inl v)) ++ List.ofFn (fun _ : Fin (p.secBytes*8) => false)))) = _
  simp only [key_wires,left,right,List.append_assoc]

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary

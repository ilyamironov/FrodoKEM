import BitUnwire

/-! Decode both header literals by slicing the tagged buses. Only the
23 opcode positions are searched. Malformed records can additionally be
checked by comparing their spelling with the canonical token at the boundary. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Assembly Fetch RewindAmplify Figure5LimitedEncoding
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private PrivateCoins.short from FiniteCoins
variable {p : Profile}

def vector (n : ℕ) (bs : List Bool) : Bits n := fun i => bs[i.val]?.getD false

theorem vector_bits {n : ℕ} (x : Bits n) : vector n (List.ofFn x) = x := by
  funext i
  simp [vector]

theorem bytes_bits {n : ℕ} (x : Ietf.Bytes n) :
    List.ofFn (bytes n x) = Figure5Wire.field x := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

def trim : List Bool → Option (List Bool)
  | [] => none
  | true :: xs => some xs.reverse
  | false :: xs => trim xs

theorem trim_ok (n : ℕ) (xs : List Bool) :
    trim (List.replicate n false ++ true :: xs.reverse) = some xs := by
  induction n with
  | zero => simp [trim]
  | succ n ih => rw [List.replicate_succ,List.cons_append,trim,ih]

theorem padded (n : ℕ) (xs : List Bool) (lt : xs.length < n) :
    List.ofFn (fun i : Fin n => Figure5LimitedEncoding.pad xs i.val) =
      xs ++ true :: List.replicate (n-xs.length-1) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_cons,List.length_replicate]; omega
  intro i hi hj
  rw [List.getElem_ofFn,Figure5LimitedEncoding.pad]
  by_cases small : i < xs.length
  · rw [dite_eq_left small,List.getElem_append_left small]
  · rw [dite_eq_right small,List.getElem_append_right (Nat.le_of_not_lt small)]
    by_cases eq : i = xs.length
    · subst i; simp
    · have pos : 0 < i-xs.length := by omega
      rw [decide_eq_false eq]
      have rr (n j : ℕ) (h : 0 < j) (b : j < (true :: List.replicate n false).length) :
          (true :: List.replicate n false)[j] = false := by
        cases j with
        | zero => omega
        | succ j => simp
      exact (rr _ _ pos _).symm

def privatePart (p : Profile) (bs : List Bool) :=
  (trim bs.reverse).bind (readAddr p)

theorem private_ok (v : Figure5QuantumCPA.Addr p) :
    privatePart p (List.ofFn (privateAddr p v)) = some v := by
  change privatePart p (List.ofFn (fun i : Fin (bits p) => Figure5LimitedEncoding.pad (serialized p v) i.val)) = _
  simp only [privatePart,padded _ _ (PrivateCoins.short p v),List.reverse_append,
    List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append,trim_ok,
    Option.bind_some,readAddr_ok]

def sharedPart (p : Profile) (bs : List Bool) : Option (PortT p) := do
  let v := (concat (a:=keyBits p) (b:=rowBits p)).symm (vector _ bs)
  let r := (concat (a:=1) (b:=8*p.seedSEBytes+8*p.seedSEBytes)).symm v.1
  let t := (concat (a:=8*p.seedSEBytes) (b:=8*p.seedSEBytes)).symm r.2
  if r.1 0 then
    return (.inr (← Figure5Wire.decodeField p.seedSEBytes (List.ofFn t.2)),v.2)
  else
    return (.inl (← Figure5Wire.decodeField p.seedSEBytes (List.ofFn t.1)),v.2)

theorem shared_ok (v : PortT p) : sharedPart p (List.ofFn (shared p v)) = some v := by
  have l (x : Seed p) : publicAddr p (.inl x) =
      concat ((fun _ : Fin 1 => false),concat (bytes p.seedSEBytes x,fun _ : Fin (8*p.seedSEBytes) => false)) := rfl
  have r (x : Seed p) : publicAddr p (.inr x) =
      concat ((fun _ : Fin 1 => true),concat ((fun _ : Fin (8*p.seedSEBytes) => false),bytes p.seedSEBytes x)) := rfl
  rcases v with ⟨x|x,y⟩ <;>
    simp [sharedPart,vector_bits,shared,pair,l,r,bytes_bits]

def readHeader (p : Profile) (bs : List Bool) : Option (Header p) := do
  let lr := divide (keyBits p + rowBits p) bs
  let ar := divide (bits p) lr.2
  return (← sharedPart p lr.1, ← privatePart p ar.1, vector _ ar.2)

theorem header_ok (v : Header p) : readHeader p (header v) = some v := by
  simp only [readHeader,header,divide_eq List.length_ofFn,
    private_ok,vector_bits]
  rw [shared_ok]
  rfl

def readTag (bs : List Bool) : Option Tag :=
  let z := vector (Fintype.card Tag) bs
  ((List.finRange _).find? z).map (Fintype.equivFin Tag).symm

theorem tag_ok (op : Tag) : readTag (tag op) = some op := by
  unfold readTag tag
  rw [vector_bits]
  dsimp only
  cases h : (List.finRange (Fintype.card Tag)).find?
      (fun i => decide ((Fintype.equivFin Tag) op = i)) with
  | none =>
    exact (List.find?_eq_none.mp h ((Fintype.equivFin Tag) op) (by simp) (by simp)).elim
  | some i =>
    have e := List.find?_some h
    have eq : (Fintype.equivFin Tag) op = i := of_decide_eq_true e
    rw [← eq,Option.map_some,Equiv.symm_apply_apply]

def readToken (p : Profile) (bs : List Bool) : Option (Token p) := do
  let a := divide 23 bs
  let b := divide (portWidth p) a.2
  return (← readTag a.1, ← readHeader p b.1, ← readHeader p b.2)

theorem token_ok (t : Token p) : readToken p (token t) = some t := by
  have size : (tag t.1).length = 23 := by rw [tag,List.length_ofFn]; decide
  simp only [readToken,token,divide_eq size,divide_eq (header_size _),tag_ok,header_ok]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary

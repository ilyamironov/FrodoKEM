import BitDecode
import UniformClock

/-! Framing the binary output for the entire adaptive instruction set.
The decoder rejects truncated and noncanonical records. Full words have
no extra representation at the boundary. The parser charges fixed scans
of the bit fields, independently of the literal values. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Assembly Fetch RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

def stride (p : Profile) := 23 + 2*portWidth p

def record (p : Profile) (bs : List Bool) : Option (Token p) := do
  let op ← readToken p bs
  if token op = bs then return op else none

theorem record_iff (bs : List Bool) (op : Token p) :
    record p bs = some op ↔ token op = bs := by
  constructor
  · unfold record
    cases h : readToken p bs with
    | none => simp
    | some v =>
      change (if token v = bs then some v else none) = _ → _
      split
      · intro e
        obtain rfl := Option.some.inj e
        assumption
      · simp
  · rintro rfl
    simp [record,token_ok]

def scan (p : Profile) : ℕ → List Bool → Option (List (Token p))
  | _, [] => some []
  | 0, _::_ => none
  | fuel+1, bs => do
    let cut := divide (stride p) bs
    let op ← record p cut.1
    let tail ← scan p fuel cut.2
    return op :: tail

theorem scan_encoded (xs : List (Token p)) (fuel : ℕ) (le : xs.length ≤ fuel) :
    scan p fuel (encode xs) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons t ts ih =>
    cases fuel with
    | zero => simp at le
    | succ fuel =>
      have size : (token t).length = stride p := token_size _
      have eq : record p (token t) = some t := (record_iff _ _).mpr rfl
      have cons : encode (t::ts) = token t ++ encode ts := List.flatMap_cons
      have h := ih fuel (Nat.le_of_succ_le_succ le)
      rw [cons]
      have ne : token t ++ encode ts ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [List.length_append,token_size,List.length_nil] at this
        omega
      have step (bs : List Bool) (ne : bs ≠ []) :
          scan p (fuel+1) bs = (do
            let cut := divide (stride p) bs
            let op ← record p cut.1
            let tail ← scan p fuel cut.2
            return op :: tail) := by cases bs with
          | nil => contradiction
          | cons b bs => rfl
      rw [step _ ne,divide_eq size]
      simp [eq,h]

theorem scan_sound {fuel : ℕ} {bs : List Bool} {ts : List (Token p)}
    (h : scan p fuel bs = some ts) : encode ts = bs ∧ ts.length ≤ fuel := by
  induction fuel generalizing bs ts with
  | zero =>
    cases bs <;> simp [scan] at h
    subst ts
    exact ⟨rfl,le_rfl⟩
  | succ fuel ih =>
    cases bs with
    | nil =>
      simp [scan] at h
      subst ts
      exact ⟨rfl,Nat.zero_le _⟩
    | cons x xs =>

      change scan p (fuel+1) (x::xs) = _ at h
      rw [scan] at h
      all_goals try exact fun h => nomatch h
      cases ok : record p (divide (stride p) (x::xs)).1 with
      | none => simp [ok] at h
      | some op =>
        cases rec : scan p fuel (divide (stride p) (x::xs)).2 with
        | none => simp [ok,rec] at h
        | some tail =>
          simp [ok,rec] at h
          subst ts
          have e := (record_iff _ _).mp ok
          obtain ⟨eq,len⟩ := ih rec
          refine ⟨?_,Nat.succ_le_succ len⟩
          change token op ++ encode tail = _
          rw [e,eq]
          exact List.take_append_drop _ _

theorem scan_iff (fuel : ℕ) (bs : List Bool) (ts : List (Token p)) :
    scan p fuel bs = some ts ↔ encode ts = bs ∧ ts.length ≤ fuel :=
  ⟨scan_sound,fun ⟨e,h⟩ => e ▸ scan_encoded ts fuel h⟩

/-- Four complete slot scans are charged by ingest. Twelve additional
record scans cover delimiting, field copies, mask selection and canonical
comparison. The opcode table has at most 23 positions of 23 bits each.
Typed IETF values give the meaning of fields stored in their wire form. -/
def price (p : Profile) (w g : ℕ) := 4*slot p w g + 12*stride p + 23*23

def frontEnd (p : Profile) (w g : ℕ) (bs : List Bool) :=
  (scan p g bs).map fun ts =>
    let result := ingest g ts ({} : Reader p w)
    (result.1.script,result.2 + ts.length*(12*stride p+23*23))

theorem run (w g : ℕ) (ts : List (Token p)) (h : ts.length ≤ g) :
    frontEnd p w g (encode ts) = some (parse w ts,ts.length*price p w g) := by
  unfold frontEnd
  rw [scan_encoded ts g h,Option.map_some,ingest_exact]
  simp only [price,Nat.mul_add,add_assoc]
  rfl

theorem enough (ts : List (Token p)) {g : ℕ} (h : (encode ts).length ≤ g) :
    ts.length ≤ g := by
  rw [encoded_size] at h
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans h

theorem price_le (p : Profile) (w g : ℕ) :
    price p w g ≤ stride p * (4*slot p w g) := by
  have h : 23 ≤ stride p := Nat.le_add_right _ _
  apply le_trans _ (Nat.mul_le_mul_right (4*slot p w g) h)
  unfold price slot stride
  omega

theorem front_bound (w g : ℕ) (ts : List (Token p)) (h : (encode ts).length ≤ g) :
    frontEnd p w g (encode ts) = some (parse w ts,ts.length*price p w g) ∧
    ts.length*price p w g ≤ g*(4*slot p w g) ∧
    ts.length*slot p w g ≤ g*slot p w g := by
  have le := enough ts h
  refine ⟨run _ _ _ le,?_,Nat.mul_le_mul_right _ le⟩
  rw [encoded_size] at h
  refine (Nat.mul_le_mul_left _ (price_le p w g)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary

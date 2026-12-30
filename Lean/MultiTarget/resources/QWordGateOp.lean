import QWordGate
import UniformTape
import MonitorAssembly

/-! Lower the static arithmetic slots to the existing finite gate alphabet.
The placement of the entire word frame must be injective. Additional work
bits and both oracle ports are preserved on every computational basis state. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule
open Frodo.KEM (Profile)
open Frodo.Algebraic QuantumPuncture Figure5Expansion PrivateCoins
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {d n w : ℕ} {p : Profile}

/-- Assign a logical frame to a disjoint set of work wires, retaining
the old values of any other work bits. -/
def place (e : Fin n ↪ Fin w) (rest : Bits w) (m : Mem) : Bits w :=
  Function.extend e (fun i => m i.val) rest

theorem place_get (e : Fin n ↪ Fin w) (rest : Bits w) (m : Mem) (i : Fin n) :
    place e rest m (e i) = m i.val :=
  e.injective.extend_apply _ _ i

theorem place_set (e : Fin n ↪ Fin w) (rest : Bits w) (m : Mem) (i : Fin n) (b : Bool) :
    place e rest (Function.update m i.val b) = Function.update (place e rest m) (e i) b := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := h
    by_cases hi : k = i
    · subst k; rw [place_get,Function.update_self,Function.update_self]
    · rw [place_get,Function.update_of_ne (Fin.val_ne_of_ne hi),
        Function.update_of_ne (e.injective.ne hi),place_get]
  · rw [Function.update_of_ne (show j ≠ e i from fun a => h ⟨i,a.symm⟩)]
    unfold place
    rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]

def ctl (e : Fin n ↪ Fin w) (t : Fin n) : Pin → Option (Fin w)
  | none => none
  | some i => if h : i < t.val then some (e ⟨i,h.trans t.isLt⟩) else none

def value (x : Bits w) : Option (Fin w) → Bool
  | none => false
  | some a => x a

theorem ctl_get (e : Fin n ↪ Fin w) (rest : Bits w) (t : Fin n) (m : Mem) (a : Pin) :
    value (place e rest m) (ctl e t a) = pin m t.val a := by
  cases a with
  | none => rfl
  | some i =>
    by_cases h : i < t.val <;> simp [ctl,h,value,pin,place_get]

theorem ctl_ne (e : Fin n ↪ Fin w) (t : Fin n) (a : Pin) (j : Fin w)
    (h : ctl e t a = some j) : j ≠ e t := by
  cases a with
  | none => contradiction
  | some i =>
    rw [ctl] at h
    split at h
    · intro he
      have eq := e.injective ((Option.some.inj h).trans he)
      have := congrArg Fin.val eq
      simp only at this
      omega
    · contradiction

def singleSlot (p : Profile) (i : Fin w) : Option (Fin w) → Option (Fin w) → List (Op p w)
  | some a,some b =>
    if a = b then [.localGate (.cx a i)] else [.localGate (.ccx a b i)]
  | _,_ => []

def lower (p : Profile) (e : Fin n ↪ Fin w) (g : Slot) : List (Op p w) :=
  if h : g.t < n then
    let t := (⟨g.t,h⟩ : Fin n)
    singleSlot p (e t) (ctl e t g.a) (ctl e t g.b)
  else []

def compile (p : Profile) (e : Fin n ↪ Fin w) (l : List Slot) := l.flatMap (lower p e)

theorem compile_length (p : Profile) (e : Fin n ↪ Fin w) (l : List Slot) :
    (compile p e l).length ≤ l.length := by
  have h (g : Slot) : (lower p e g).length ≤ 1 := by
    unfold lower
    split
    · dsimp only
      unfold singleSlot
      split
      · split <;> simp
      · simp
    · simp
  unfold compile
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := h x
    omega

variable (h : Tape p) (T : Table p)

theorem block_append (l r : List (Op p w)) (v : State (Register p w)) :
    Assembly.gate h T (block (l++r)) v =
      Assembly.gate h T (block r) (Assembly.gate h T (block l) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact ih (Assembly.gate h T a.lower v)

def ket (z : Header p) (x : Bits w) : State (Register p w) :=
  EuclideanSpace.single (z,x) 1

private theorem toggle_basis (z : Header p) (x : Bits w) (i : Fin w)
    (q : Register p w → Bool) (ok : ∀ y a, q (y,Local.flip i a) = q (y,a)) :
    Local.toggleGate i q ok (ket z x) =
      ket z (Function.update x i (x i ^^ q (z,x))) := by
  unfold Local.toggleGate ket
  rw [EuclideanSpace.piLpCongrLeft_single]
  cases e : q (z,x) <;> simp [Local.toggle,e,Local.flip]

private theorem slot_basis (z : Header p) (x : Bits w) (i : Fin w) (a b : Option (Fin w))
    (ha : ∀ j, a = some j → j ≠ i) (hb : ∀ j, b = some j → j ≠ i) :
    Assembly.gate h T (block (singleSlot p i a b)) (ket z x) =
      ket z (Function.update x i (x i ^^ (value x a && value x b))) := by
  cases a with
  | none => simp only [value,Bool.false_and,Bool.xor_false,Function.update_eq_self]; rfl
  | some a =>
    cases b with
    | none => simp only [value,Bool.and_false,Bool.xor_false,Function.update_eq_self]; rfl
    | some b =>
      by_cases e : a = b
      · subst b
        simp only [value,Bool.and_self,singleSlot,ite_true]
        change (Local.cx a i).run (ket z x) = _
        rw [Local.run,dite_eq_left (ha _ rfl)]
        exact toggle_basis _ _ _ _ _
      · simp only [value,singleSlot,e,ite_false]
        change (Local.ccx a b i).run (ket z x) = _
        rw [Local.run,dite_eq_left ⟨ha _ rfl,hb _ rfl,e⟩]
        exact toggle_basis _ _ _ _ _

private theorem lower_basis (z : Header p) (e : Fin n ↪ Fin w) (rest : Bits w) (m : Mem)
    (g : Slot) (ht : g.t < n) :
    Assembly.gate h T (block (lower p e g)) (ket z (place e rest m)) =
      ket z (place e rest (g.act m)) := by
  let i : Fin n := ⟨g.t,ht⟩
  rw [lower,dite_eq_left ht]
  rw [slot_basis h T z _ _ _ _ (ctl_ne e i g.a) (ctl_ne e i g.b)]
  rw [ctl_get,ctl_get,place_get,Slot.act,place_set e rest m i]
  rfl

theorem compile_basis (z : Header p) (e : Fin n ↪ Fin w) (rest : Bits w) (m : Mem)
    (l : List Slot) {a : ℕ} (r : Range a n l) :
    Assembly.gate h T (block (compile p e l)) (ket z (place e rest m)) =
      ket z (place e rest (exec l m)) := by
  induction l generalizing m with
  | nil => rfl
  | cons g l ih =>
    rw [compile,List.flatMap_cons,block_append,lower_basis h T z _ _ _ _ (r g (List.mem_cons_self ..)).2]
    exact ih _ (fun v hv => r v (List.mem_cons_of_mem _ hv))

def adder (p : Profile) (d : ℕ) (e : Fin (2*d+addScratch d+d) ↪ Fin w) :=
  compile p e (addSlots d)

def multiplier (p : Profile) (d : ℕ) (e : Fin (2*d+mulScratch d+d) ↪ Fin w) :=
  compile p e (mulSlots d)

theorem adder_length (p : Profile) (d : ℕ) (e : Fin (2*d+addScratch d+d) ↪ Fin w) :
    (adder p d e).length ≤ addGates d :=
  (compile_length p e (addSlots d)).trans (addSlots_length d).le

theorem multiplier_length (p : Profile) (d : ℕ) (e : Fin (2*d+mulScratch d+d) ↪ Fin w) :
    (multiplier p d e).length ≤ mulGates d :=
  (compile_length p e (mulSlots d)).trans (mulSlots_length d).le

theorem adder_basis (z : Header p) (e : Fin (2*d+addScratch d+d) ↪ Fin w) (rest : Bits w)
    (x y out : Residue d) :
    Assembly.gate h T (block (adder p d e))
      (ket z (place e rest (layout (addScratch d) x y out))) =
      ket z (place e rest (layout (addScratch d) x y (out ^^^ (x+y)))) := by
  rw [adder,compile_basis h T z e rest _ _ (addSlots_range d),addSlots_eq,addXor_eq]

theorem multiplier_basis (z : Header p) (e : Fin (2*d+mulScratch d+d) ↪ Fin w) (rest : Bits w)
    (x y out : Residue d) :
    Assembly.gate h T (block (multiplier p d e))
      (ket z (place e rest (layout (mulScratch d) x y out))) =
      ket z (place e rest (layout (mulScratch d) x y (out ^^^ (x*y)))) := by
  rw [multiplier,compile_basis h T z e rest _ _ (mulSlots_range d),mulSlots_eq,mulXor_eq]

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Schedule

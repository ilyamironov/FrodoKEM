import AddressFragment
import RouteEmbed

/-! Gate-by-gate placement of the indexed address machine. The header and
both address buses stay shared. All other work bits are spectators. The
two simulations are separate because the private physical instruction
directly evaluates the raw input, including on non-canonical inputs. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Install
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}
variable (f : Fin n ↪ Fin w) (r : Bits w)

/-- Place an interval of work wires. The last scratch wire is always free. -/
def interval (d : ℕ) (h : d+n ≤ w) : Fin n ↪ Fin (w+1) where
  toFun i := ⟨d+i.val,by omega⟩
  inj' _ _ he := Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

def low (h : n ≤ w) : Fin n ↪ Fin (w+1) := interval 0 (by omega)
def high (h : n ≤ w) : Fin n ↪ Fin (w+1) := interval (w-n) (by omega)

@[simp] theorem low_val (h : n ≤ w) (i : Fin n) : (low h i).val = i.val := Nat.zero_add _
@[simp] theorem high_val (h : n ≤ w) (i : Fin n) : (high h i).val = (w-n)+i.val := rfl

theorem high_last (h : n+1 ≤ w) (j : Fin (w+1)) (hj : j.val+1 = w) :
    high h (Fin.last n) = j := by
  apply Fin.ext
  rw [high_val, Fin.val_last]
  omega

def embed (x : Space p n) : Space p w := (x.1, Placement.put f r x.2)

theorem injective : Function.Injective (embed (p := p) f r) := by
  intro x y e
  have ef := congrArg (fun t : Space p w => t.1) e
  have es := congrArg (fun t : Space p w => t.2) e
  exact Prod.ext ef (Placement.put_injective f r es)

@[simp] theorem bit (x : Space p n) (i : Fin n) :
    (embed f r x).2.2 (f i) = x.2.2 i := Placement.read f r _ _

theorem outside (x : Space p n) (j : Fin w) (hj : ∀ i, f i ≠ j) :
    (embed f r x).2.2 j = r j := Placement.outside f r _ _ hj

def instr : Instr p n → Instr p w
  | .legacy g => .legacy (Placement.op f g)
  | .write i j => .write (f i) j
  | .read j i => .read j (f i)
  | .queryT => .queryT
  | .queryH => .queryH

def code (xs : List (Instr p n)) := xs.map (instr f)

@[simp] theorem length (xs : List (Instr p n)) : (code f xs).length = xs.length :=
  List.length_map _

@[simp] theorem append (xs ys : List (Instr p n)) :
    code f (xs ++ ys) = code f xs ++ code f ys := List.map_append

@[simp] theorem price (g : Instr p n) (t : ℕ) : (instr f g).price t = g.price t := by
  cases g with
  | legacy g => exact Placement.physical_op _ _ _
  | _ => rfl

@[simp] theorem cost (xs : List (Instr p n)) (t : ℕ) :
    bill t (code f xs) = bill t xs := by simp [bill,charge,code,Function.comp_def]

theorem weight (g : Instr p n) (a b d : ℕ) :
    (instr f g).lower.weighted a b d = g.lower.weighted a b d := by
  cases g with
  | legacy g =>
    rw [instr,Instr.lower,Instr.lower,Program.weighted_reserve,Program.weighted_reserve]
    cases g <;> rfl
  | _ => rfl

@[simp] theorem weights (xs : List (Instr p n)) (a b d : ℕ) :
    (run (code f xs)).weighted a b d = (run xs).weighted a b d := by
  rw [weighted,weighted]
  simp only [code,List.map_map,Function.comp_def]
  have eq : (fun g : Instr p n => (instr f g).lower.weighted a b d) =
      fun g => g.lower.weighted a b d := funext fun g => weight f g a b d
  rw [eq]

@[simp] theorem calls (xs : List (Instr p n)) :
    (run (code f xs)).calls = (run xs).calls := by
  rw [Program.weighted_calls,Program.weighted_calls,weights]

@[simp] theorem requests (xs : List (Instr p n)) (c : Coins p q) :
    (compile c (code f xs)).queries = (compile c xs).queries := by
  rw [queries,queries,weights]

open private Placement.replace from RouteEmbed

theorem logical_step (g : Instr p n) (h : Tape p) (T : Table p) :
    Along (embed f r) (gate h T g.lower) (gate h T (instr f g).lower) := by
  cases g with
  | legacy a =>
    simp only [instr,Instr.lower,gate,Program.reserve_run]
    rintro s t eq ⟨m,x⟩
    exact Placement.op_along f r h T a
      (WithLp.toLp 2 fun y => s (m,y)) (WithLp.toLp 2 fun y => t (m,y))
      (fun y => eq (m,y)) x
  | write i j =>
    intro s t eq x
    change t (put x.1 ((Placement.put f r x.2).2 (f i)) j, Placement.put f r x.2) =
      s (put x.1 (x.2.2 i) j, x.2)
    rw [Placement.read]
    exact eq (put x.1 (x.2.2 i) j,x.2)
  | read j i =>
    intro s t eq x
    change t (x.1,x.2.1,flipAt (f i) (get x.1 j) (Placement.put f r x.2).2) =
      s (x.1,x.2.1,flipAt i (get x.1 j) x.2.2)
    rw [← eq]
    simp only [flipAt,embed,Placement.put,Local.flip]
    split <;> first | rfl | rw [Placement.replace,f.injective.extend_apply]
  | queryT =>
    intro s t eq x
    obtain ⟨⟨a,b,z,y,u,v,d⟩,rfl⟩ := (publicView p n).symm.surjective x
    change gate h T (shared p w) t
      ((WidePort.Switch.address p (a,z),y),((u,b),v),Function.extend f d r) =
      gate h T (shared p n) s ((WidePort.Switch.address p (a,z),y),((u,b),v),d)
    rw [shared_at,shared_at]
    exact eq ((WidePort.Switch.address p (a,z),y),
      ((u,QROM.wordXor b (publicCode p (Shared.read T a))),v),d)
  | queryH =>
    intro s t eq x
    obtain ⟨m,⟨u,a,b⟩,d⟩ := x
    change gate h T (privateHash p w) t (m,(u,a,b),Function.extend f d r) =
      gate h T (privateHash p n) s (m,(u,a,b),d)
    rw [logical_at,logical_at]
    exact eq (m,(u,a,QROM.wordXor b
      (privateCode p (h (Equiv.swap (blank p) (decodePrivate p m.2) a)))),d)

theorem physical_step (g : Instr p n) (c : Coins p q) (T : Table p) :
    Along (embed f r) ((physical c g).run T) ((physical c (instr f g)).run T) := by
  cases g with
  | queryH =>
    intro s t eq x
    exact eq (x.1,(x.2.1.1,x.2.1.2.1,
      QROM.wordXor x.2.1.2.2 (WidePort.answer c x.1.2)),x.2.2)
  | legacy a => exact logical_step f r (.legacy a) (PrivateCoins.eval c) T
  | read j i => exact logical_step f r (.read j i) (PrivateCoins.eval c) T
  | write i j => exact logical_step f r (.write i j) (PrivateCoins.eval c) T
  | queryT => exact logical_step f r (.queryT (w:=n)) (PrivateCoins.eval c) T

theorem logical (xs : List (Instr p n)) (h : Tape p) (T : Table p) :
    Along (embed f r) (gate h T (run xs)) (gate h T (run (code f xs))) := by
  induction xs with
  | nil => exact fun _ _ eq => eq
  | cons g gs ih => exact (logical_step f r g h T).then_gate ih

theorem actual (xs : List (Instr p n)) (c : Coins p q) (T : Table p) :
    Along (embed f r) ((compile c xs).run T) ((compile c (code f xs)).run T) := by
  induction xs with
  | nil => exact fun _ _ eq => eq
  | cons g gs ih => exact (physical_step f r g c T).then_gate ih

variable {I : Type} [Fintype I] {e : I → Space p n}

theorem compose {U : Unitary I} {V : Unitary (Space p n)} {W : Unitary (Space p w)}
    (a : Along e U V) (b : Along (embed f r) V W) :
    Along (embed f r ∘ e) U W := by
  intro s t he i
  let z : State (Space p n) := WithLp.toLp 2 fun x => t (embed f r x)
  exact (b z t (fun _ => rfl) (e i)).trans (a s z he i)

def fragment {a : Program p I} (x : Fragment e a) : Fragment (embed f r ∘ e) a where
  code := code f x.code
  logical h T := compose f r (x.logical h T) (logical f r x.code h T)
  physical c T := compose f r (x.physical c T) (actual f r x.code c T)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Install

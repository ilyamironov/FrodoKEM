import FreeDetect
import SynthFieldEndpoint
import PrepLift

/-! Three dependent private queries. Each temporary answer remains in
a separate port while it controls later addresses. We uncompute the
ports in reverse order. Only the last answer is masked off-code. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumChallengeCell
open Physical.HeaderGate SHAKEMatrix
open FreeDetect (Port clear)
open SynthField.Response (Buf)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I : Type} [Fintype I]
local notation "A" => SynthField.Response.Addr p
local notation "B" => Buf p
local notation "P" => Port p
local notation "c₀" => clear p

variable (a : I → SynthField.Response.Addr p) (b : Buf p → I → SynthField.Response.Addr p) (d : Buf p → Buf p → I → SynthField.Response.Addr p) (op : Buf p → Unitary I)
variable (h : Tape p) (T : Table p)

namespace Cascade

def word (h : Tape p) (u : A) := privateCode p (h (FreeDetect.decode p u))
def cell (p : Profile) (v : Buf p) : Port p := ((clear p).1,v)
def next (x : P × I) := b x.1.2 x.2
def last (x : P × P × I) := d x.2.1.2 x.1.2 x.2.2
def lift (r : B) : Unitary (P × P × I) :=
  act fun _ => act fun _ => op r
def first : Program p (P × P × P × I) :=
  ((FreeDetect.request a).reserve P).reserve P
def second : Program p (P × P × P × I) :=
  (FreeDetect.request (next b)).reserve P

theorem one_at (s : State (P × P × I)) (u : P) (x : I) (v : B) :
    gate h T ((FreeDetect.request a).reserve P) s (u,cell p v,x) =
      s (u,cell p (QROM.wordXor v (word h (a x))),x) := by
  rw [Assembly.gate,Program.reserve_run]
  exact FreeDetect.request_at a h T (WithLp.toLp 2 fun i => s (u,i)) x v

theorem first_at (s : State (P × P × P × I)) (u v : P) (x : I) (z : B) :
    gate h T (first a) s (u,v,cell p z,x) =
      s (u,v,cell p (QROM.wordXor z (word h (a x))),x) := by
  rw [first,Assembly.gate,Program.reserve_run]
  exact one_at a h T (WithLp.toLp 2 fun i => s (u,i)) v x z

theorem xor_zero (z : B) : QROM.wordXor (fun _ => false) z = z := by
  funext i; simp [QROM.wordXor]

theorem xor_self (z : B) : QROM.wordXor z z = fun _ => false := by
  funext i; simp [QROM.wordXor]

open FreeDetect in
theorem read_at (s : State (P × I)) (x : I)
    (locality : ∀ r (s t : State I), (∀ y, a y = a x → t y = s y) → op r t x = op r s x) :
    gate h T (FreeDetect.read a op) s (c₀,x) =
      op (WidePort.specification h (a x)) (WithLp.toLp 2 fun y => s (c₀,y)) x := by
  change gate h T (request a) (middle a op (gate h T (request a) s))
    (((clear p).1,fun _ => false),x) = _
  rw [request_at,xor_zero (p:=p),middle_at,masked]
  apply locality
  intro y hy
  let z := word h (a x)
  change gate h T (request a) s ((line (tag p ∘ a)).symm (tag p (a x),z,y)) = _
  have good : (line (tag p ∘ a)).symm (tag p (a x),z,y) = (((clear p).1,z),y) := by
    rw [← hy]
    exact Prod.ext (Prod.ext (Equiv.swap_apply_right _ _) rfl) rfl
  rw [good,request_at,hy]
  change s (cell p (QROM.wordXor z z),y) = _
  rw [xor_self (p:=p)]
  rfl

end Cascade
open Cascade

def read3 : Program p (P × P × P × I) :=
  .seq (first a) (.seq (second b)
    (.seq (FreeDetect.read (last d) (lift op)) (.seq (second b) (first a))))

theorem read3_calls : (read3 a b d op).calls = 6 := rfl

theorem read3_queries : ((read3 a b d op).lower h).queries = 0 := rfl

theorem read3_price (v x y : ℕ) :
    (read3 a b d op).weighted v x y = 6*v + y := by
  change v + (v + ((v + (y+v)) + (v+v))) = _
  omega

theorem read3_ok (V : Unitary I)
    (at_x : ∀ ψ x, V ψ x = op (WidePort.specification h
      (d (word h (a x)) (word h (b (word h (a x)) x)) x)) ψ x)
    (locality : ∀ r (s t : State I) x, (∀ y, a y = a x → (∀ v, b v y = b v x) →
      (∀ v w, d v w y = d v w x) → t y = s y) → op r t x = op r s x) :
    Along (fun x => (c₀,c₀,c₀,x)) V (gate h T (read3 a b d op)) := by
  intro s t he x
  let r₁ := word h (a x)
  let r₂ := word h (b r₁ x)
  let i := (cell p r₂,cell p r₁,x)
  let t₁ := gate h T (first a) t
  let t₂ := gate h T (second b) t₁
  let t₃ := gate h T (FreeDetect.read (last d) (lift op)) t₂
  change gate h T (first a) (gate h T (second b) t₃)
    (c₀,c₀,cell p (fun _ => false),x) = V s x
  rw [first_at,xor_zero (p:=p),at_x]
  change gate h T ((FreeDetect.request (next b)).reserve P) t₃
    (c₀,cell p (fun _ => false),cell p r₁,x) = _
  rw [one_at,xor_zero (p:=p)]
  have loc : ∀ r (s t : State (P × P × I)),
      (∀ j, last d j = last d i → t j = s j) → lift op r t i = lift op r s i := by
    intro r u v hx
    change op r (WithLp.toLp 2 fun y => v (cell p r₂,cell p r₁,y)) x =
      op r (WithLp.toLp 2 fun y => u (cell p r₂,cell p r₁,y)) x
    apply locality
    intro y _ _ hd
    exact hx (cell p r₂,cell p r₁,y) (hd r₁ r₂)
  change t₃ (c₀,i) = _
  unfold t₃
  rw [read_at _ _ h T t₂ i loc]
  change op (WidePort.specification h (d r₁ r₂ x))
    (WithLp.toLp 2 fun y => t₂ (c₀,cell p r₂,cell p r₁,y)) x = _
  apply locality
  intro y ha hb _
  change gate h T ((FreeDetect.request (next b)).reserve P) t₁
    (c₀,cell p r₂,cell p r₁,y) = s y
  rw [one_at,show next b (cell p r₁,y) = b r₁ x from hb r₁,xor_self (p:=p)]
  change gate h T (first a) t (c₀,c₀,cell p r₁,y) = _
  rw [first_at,ha,xor_self (p:=p)]
  exact he y

end
end Frodo.Security.SeedOnly.UniformGate.Free

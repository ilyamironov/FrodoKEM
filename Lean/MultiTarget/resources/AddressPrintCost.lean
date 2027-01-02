import AddressPrint
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (line encode natBits pinBits encode_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n d : ℕ} {W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v : ∀ i, X i → List ℕ → ℕ}

/-! The meter accounts for the size of the finite transition table
and for the step bound at a specified stack reserve. The profile, the
control programs and all dimensions may vary in the polynomial lemma. -/
open Script (loopStates loopTime)
variable {f g : ∀ i, X i → List ℕ → List Bool}

def meter (a : Script input d f) (i R : ℕ) := a.states + a.time i R

theorem meter_append (a : Script input d f) (b : Script input d g) (i R : ℕ) :
    meter (a.append b) i R = meter a i R + meter b i R := by
  unfold meter
  rw [Script.append_states]
  change a.states + b.states + (a.time i R + b.time i R) = _
  omega

theorem meter_fixed (l : List Bool) (i R : ℕ) :
    meter (Script.fixed (input:=input) (d:=d) l) i R = 2*(l.length+1) := by
  rw [meter,Script.fixed_states,Script.fixed_time,two_mul]

theorem meter_congr (a : Script input d f) (h : ∀ i x r, r.length = d → f i x r = g i x r)
    (i R : ℕ) : meter (a.congr h) i R = meter a i R := rfl

def loopFee (s k R m : ℕ) := loopStates s m + loopTime k R m

def Bound (c : Counter input d v) (i R s k : ℕ) :=
  (c.program (α:=Bool)).states ≤ s ∧ c.time i R ≤ k

theorem cursor_le (c : Counter input d v) (l : List Bool) (i R s k : ℕ)
    (h : Bound c i R s k) :
    meter (Script.cursor c l) i R ≤ loopFee s k R (l.length+1) := by
  rw [Script.cursor,meter_congr,meter,Script.forCounter_states,
    Script.forCounter_time,Script.fixed_states,Script.fixed_time]
  have hs := h.1
  have ht := h.2
  unfold loopFee loopStates loopTime Script.loopSize Script.loopCost Script.cleanup
  dsimp only
  gcongr

def wireFee (n s k R : ℕ) := 2*(n+8) + loopFee s k R 2
def price (n s k R : ℕ) := 2*(n * wireFee n s k R+2)+6

theorem write_le (j : Pin p) (c : Counter input d v) (i R s k : ℕ)
    (hj : (pinBits j).length ≤ n+2) (h : Bound c i R s k) :
    meter (write j c) i R ≤ wireFee n s k R := by
  rw [write,meter_congr,meter_append,meter_append,meter_fixed,meter_fixed,head,List.length_append]
  have t := cursor_le c [true] i R s k h
  change meter (Script.cursor c [true]) i R ≤ loopFee s k R 2 at t
  simp only [List.length_cons,List.length_nil]
  unfold wireFee
  omega

variable (src : ∀ i, X i → List ℕ → Fin n → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))

theorem route_le (port : Fin n → Pin p) (js : List (Fin n)) (i R s k : ℕ)
    (hp : ∀ j, (pinBits (port j)).length ≤ n+2)
    (hc : ∀ j, Bound (ctrl j) i R s k) :
    meter (route src ctrl port js) i R ≤ js.length * wireFee n s k R + 2 := by
  induction js with
  | nil => rw [List.length_nil,Nat.zero_mul];exact le_rfl
  | cons j js ih =>
    erw [route,meter_append,List.length_cons,Nat.succ_mul]
    have t := write_le (port j) _ i R s k (hp j) (hc j)
    exact (Nat.add_le_add t ih).trans_eq (by omega)

theorem invoke_le (port : Fin n → Pin p) (op : Bool) (i R s k : ℕ)
    (hp : ∀ j, (pinBits (port j)).length ≤ n+2)
    (hc : ∀ j, Bound (ctrl j) i R s k) :
    meter (invoke src ctrl port op) i R ≤ price n s k R := by
  have t := route_le src ctrl port (List.finRange _) i R s k hp hc
  rw [List.length_finRange] at t
  unfold invoke
  rw [meter_congr,meter_append,meter_append,meter_fixed,price]
  simp only [List.length_cons,List.length_nil]
  omega

theorem invokeT_le
    (src : ∀ i, X i → List ℕ → Fin (keyBits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val)) (i R s k : ℕ)
    (hc : ∀ j, Bound (ctrl j) i R s k) :
    meter (invokeT (p:=p) src ctrl) i R ≤ price (keyBits p) s k R :=
  invoke_le (p:=p) src ctrl Sum.inl false i R s k
    (by intro j;simp [pinBits,natBits]) hc

theorem invokeH_le
    (src : ∀ i, X i → List ℕ → Fin (bits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val)) (i R s k : ℕ)
    (hc : ∀ j, Bound (ctrl j) i R s k) :
    meter (invokeH (p:=p) src ctrl) i R ≤ price (bits p) s k R :=
  invoke_le (p:=p) src ctrl Sum.inr true i R s k
    (by intro j;simp [pinBits,natBits]) hc

variable {S K R N M : ℕ → ℕ}

theorem loop_poly (s : Poly S) (k : Poly K) (r : Poly R) (m : Poly M) :
    Poly fun i => loopFee (S i) (K i) (R i) (M i) := by
  have states : Poly fun i => loopStates (S i) (M i) :=
    s.add ((Poly.const _).add ((Poly.const _).add
      ((Poly.const _).add ((Poly.const 2).mul (m.add (Poly.const _))))))
  have e := ((((Poly.const 2).mul k).add (Poly.const 2)).add r).add (Poly.const 1)
  exact states.add (k.add (((Poly.const 100).mul e).add
    ((k.mul (((Poly.const 3000).mul e).add m)).add (((Poly.const 1000).mul e).mul e))))

theorem price_poly (n : Poly N) (s : Poly S) (k : Poly K) (r : Poly R) :
    Poly fun i => price (N i) (S i) (K i) (R i) := by
  have w := ((Poly.const 2).mul (n.add (Poly.const 8))).add (loop_poly s k r (Poly.const 2))
  exact ((Poly.const 2).mul ((n.mul w).add (Poly.const 2))).add (Poly.const 6)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print

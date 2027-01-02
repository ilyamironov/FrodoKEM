import JointTape

/-! A canonical alternating shape for a program whose oracle tags are
    public. Consecutive local unitaries are composed in execution order.
    This normalization preserves each oracle occurrence, including two
    consecutive calls on identical wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Item
open QuantumPuncture
noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {K : Type} [Fintype K]

local notation "one" => LinearIsometryEquiv.refl ℂ (State K)

/-- One local gate before each query and one after the last query. -/
def normalize : List (Item K) → List (Unitary K)
  | [] => [one]
  | .ask _ :: xs => one :: normalize xs
  | .fixed U :: xs =>
    let slots := normalize xs
    U.trans (slots.headD one) :: slots.tail

/-- The public tags determine the skeleton of the list. A missing slot
    defaults to identity. The normalized vector has the exact length. -/
def weave (slots : List (Unitary K)) : List Bool → List (Item K)
  | [] => [.fixed (slots.headD one)]
  | b::bs => .fixed (slots.headD one) :: .ask b :: weave slots.tail bs

theorem normalize_length (xs : List (Item K)) :
    (normalize xs).length = (calls xs).length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | ask b =>
      change (one :: normalize xs).length = (b :: calls xs).length + 1
      rw [List.length_cons,List.length_cons,ih]
    | fixed U =>
      change (U.trans ((normalize xs).headD one) :: (normalize xs).tail).length =
        (calls xs).length + 1
      rw [List.length_cons,List.length_tail,ih,Nat.add_sub_cancel]

theorem calls_weave (slots : List (Unitary K)) (tags : List Bool) :
    calls (weave slots tags) = tags := by
  induction tags generalizing slots with
  | nil => rfl
  | cons b bs ih =>
    change b :: calls (weave slots.tail bs) = b :: bs
    rw [ih]

theorem weave_length (slots : List (Unitary K)) (tags : List Bool) :
    (weave slots tags).length = 2 * tags.length + 1 := by
  induction tags generalizing slots with
  | nil => rfl
  | cons b bs ih =>
    rw [weave,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem eval_weave (q : Bool → Unitary K) (xs : List (Item K)) :
    eval q (weave (normalize xs) (calls xs)) = eval q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | ask b =>
      change (q b).trans (eval q (weave (normalize xs) (calls xs))) =
        (q b).trans (eval q xs)
      rw [ih]
    | fixed U =>
      change eval q (weave (U.trans ((normalize xs).headD one) :: (normalize xs).tail) (calls xs)) =
        U.trans (eval q xs)
      rw [← ih]
      cases calls xs <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join.Item

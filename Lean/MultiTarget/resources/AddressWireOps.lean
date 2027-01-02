import AddressWirePorts
import WidePortPins
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

/-! Indexed CNOTs transfer bits to and from the two address buses.
Legacy gates operate on the original register with both buses reserved. -/

def get (m : Bus p) : Pin p → Bool
  | .inl i => m.1 i
  | .inr j => m.2 j

def flipAt (i : Fin n) (b : Bool) (x : Bits n) := if b then Local.flip i x else x
def put (m : Bus p) (c : Bool) : Pin p → Bus p
  | .inl i => (flipAt i c m.1,m.2)
  | .inr j => (m.1,flipAt j c m.2)

theorem twice (i : Fin n) (b : Bool) (x : Bits n) : flipAt i b (flipAt i b x) = x := by
  cases b <;> simp [flipAt]

theorem put_twice (m : Bus p) (b : Bool) (j : Pin p) : put (put m b j) b j = m := by
  cases j <;> simp [put,twice]

def send (i : Fin w) (j : Pin p) : Unitary (Space p w) :=
  let f := fun x : Space p w => (put x.1 (x.2.2 i) j,x.2)
  have hf : Function.Involutive f := fun _ => Prod.ext (put_twice ..) rfl
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f hf hf)

def receive (j : Pin p) (i : Fin w) : Unitary (Space p w) :=
  let f := fun x : Space p w => (x.1,x.2.1,flipAt i (get x.1 j) x.2.2)
  have hf : Function.Involutive f := fun _ => Prod.ext rfl (Prod.ext rfl (twice ..))
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f hf hf)

inductive Instr (p : Profile) (w : ℕ)
  | legacy (g : Op p w)
  | write (i : Fin w) (j : Pin p)
  | read (j : Pin p) (i : Fin w)
  | queryT
  | queryH

def Instr.lower : Instr p w → Program p (Space p w)
  | .legacy g => g.lower.reserve (Bus p)
  | .write i j => .block (.fixed (send i j))
  | .read j i => .block (.fixed (receive j i))
  | .queryT => shared p w
  | .queryH => privateHash p w

def run : List (Instr p w) → Program p (Space p w)
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | g::gs => .seq g.lower (run gs)

theorem run_append (xs ys : List (Instr p w)) (h : Tape p) (T : Table p) :
    gate h T (run (xs ++ ys)) = (gate h T (run xs)).trans (gate h T (run ys)) := by
  induction xs with
  | nil => ext ψ x; rfl
  | cons g gs ih =>
    change (gate h T g.lower).trans (gate h T (run (gs ++ ys))) = _
    rw [ih]
    ext ψ x
    rfl

theorem legacy_run (xs : List (Op p w)) :
    run (xs.map Instr.legacy) = (block xs).reserve (Bus p) := by
  induction xs with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,run,ih];rfl

theorem legacy_ok (xs : List (Op p w)) (h : Tape p) (T : Table p) (m : Bus p) :
    Physical.HeaderGate.Along (Prod.mk m) (gate h T (block xs))
      (gate h T (run (xs.map Instr.legacy))) := by
  rw [legacy_run,gate,gate,Program.reserve_run]
  intro s t eq x
  change (gate h T (block xs)) (WithLp.toLp 2 fun r => t (m,r)) x = _
  exact congrArg (fun z => (gate h T (block xs)) z x) (by ext r;exact eq r)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

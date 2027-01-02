import FreeHeldWire
import FreeReindex
import FreeLocal

/-! Private-port translation for a list which contains no shared reads.
All operations are under a common coherent guard. The extra register Y,
the selector and the borrowed word are preserved throughout. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Hold
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumChallengeCell
open Physical.HeaderGate WidePort Coherent.Synth
open Shared.Circuit.Predicate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {n t : ℕ} {F I : Type} [Fintype F] [Fintype I]
    (test : F → Bool) (B : ℕ) (Y : Type) [Fintype Y]
local notation "P" => FreeDetect.Port p
local notation "Z" => Space F B (Y × Full.Target p n)
local notation "guard" => guarded test B Y

def localStep (p : Profile) (U : Unitary I) :
    Program p (FreeDetect.Port p × Space F B (Y × I)) :=
  .block (.fixed (act fun _ : FreeDetect.Port p => guard U))

theorem localStep_ok (h : Tape p) (T : Table p) (U : Unitary I) :
    Along (FreeDetect.ext p) (guard U) (gate h T (localStep test B Y p U)) :=
  passive _ _

def one (g : Op p n) : Program p (P × Z) :=
  match g with
  | .privateHash => read test B Y (hashPins p n (Wide.extra p))
  | _ => localStep test B Y p ((Full.lower (fun i : Fin (2*0) => Fin.elim0 i) g).run (dummy p))

def compile : List (Op p n) → Program p (P × Z)
  | [] => localStep test B Y p (LinearIsometryEquiv.refl ℂ _)
  | g :: gs => .seq (one test B Y g) (compile gs)

variable (coin : Coins p t) (h : Tape p) (T : Table p)
    (ha : WidePort.answer coin = WidePort.specification h)

include ha in
theorem one_ok (g : Op p n) (hg : g.lower.weighted 0 1 0 = 0) :
    Along (FreeDetect.ext p) (guard ((Full.lower coin g).run T))
      (gate h T (one test B Y g)) := by
  cases g with
  | privateHash => exact issue test B Y _ coin h T ha
  | shared => exact (Nat.one_ne_zero hg).elim
  | localGate b =>
    let f : Coins p 0 := fun i => Fin.elim0 i
    obtain ⟨same,nq⟩ := SynthField.Plan.local_lower (Wide.one b) (Wide.one_local _)
      (PrivateCoins.eval coin) (PrivateCoins.eval f)
    rw [Full.lower,Shared.Circuit.independent _ nq T (dummy p),same]
    exact localStep_ok test B Y h T _
  | tap => exact localStep_ok test B Y h T _
  | drive => exact localStep_ok test B Y h T _

include ha in
theorem compile_ok (gs : List (Op p n)) (hg : (block gs).weighted 0 1 0 = 0) :
    Along (FreeDetect.ext p) (guard ((Full.compile coin gs).run T))
      (gate h T (compile test B Y gs)) := by
  induction gs with
  | nil => exact localStep_ok test B Y h T _
  | cons g gs ih =>
    change g.lower.weighted 0 1 0 + (block gs).weighted 0 1 0 = 0 at hg
    obtain ⟨ha₀,hb₀⟩ := Nat.add_eq_zero_iff.mp hg
    rw [Full.compile,Shared.Circuit.run,← guarded_trans]
    exact (one_ok test B Y coin h T ha g ha₀).then_gate (ih hb₀)

theorem compile_price (gs : List (Op p n)) (v x y : ℕ) :
    (compile test B Y gs).weighted v x y =
      (2 * (block gs).weighted 1 0 0)*v + (gs.length+1)*y := by
  have single (g : Op p n) :
      (one test B Y g).weighted v x y = (2*g.lower.weighted 1 0 0)*v + y := by
    cases g with
    | privateHash => change v + (y + v) = (2 * 1)*v+y; ring
    | _ => change y = (2*0)*v+y; ring
  induction gs with
  | nil => change y = (2*0)*v+(0+1)*y; ring
  | cons g gs ih =>
    rw [compile,Program.weighted,single,ih,block,Program.weighted,List.length_cons]
    ring

end
end Frodo.Security.SeedOnly.UniformGate.Free.Hold

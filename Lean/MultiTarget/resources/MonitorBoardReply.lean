import AddressBus
import AddressCanonicalBoard

/-! Pointwise semantics for one detector query.  All statements concerning
the logical program quantify over every private tape. The seeded program is
only compared at the address that the preceding circuit actually writes. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate MatrixOracle RewindAmplify
open scoped Classical InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ} {I K : Type} [Fintype I] [Fintype K]

namespace Install

def Moves (U : Unitary I) (x y : I) := ∀ ψ, U ψ y = ψ x

namespace Moves
variable {U U' : Unitary I} {V : Unitary K} {x y z : I}

theorem next (a : Moves U x y) (b : Moves U' y z) : Moves (U.trans U') x z :=
  fun ψ => (b (U ψ)).trans (a ψ)

theorem along {e : I → K} (a : Moves U x y) (b : Along e U V) : Moves V (e x) (e y) :=
  fun ψ => (b (WithLp.toLp 2 fun i => ψ (e i)) ψ (fun _ => rfl) y).trans (a _)

theorem column (a : Moves U x y) : prepared U x = Loader.vector y := by
  apply ext_inner_right ℂ
  intro ψ
  obtain ⟨v,rfl⟩ := U.surjective ψ
  change inner ℂ (U (Loader.vector x)) (U v) = _
  rw [U.inner_map_map]
  simp only [Loader.vector,EuclideanSpace.inner_single_left,map_one,one_mul]
  exact (a v).symm

theorem hit (a : Moves U x y) : prepared U x y ≠ 0 := by rw [a.column];simp [Loader.vector]

theorem unique (a : Moves U x y) (nz : prepared U x z ≠ 0) : z = y := by
  rw [a.column] at nz
  by_contra he
  exact nz (by simp [Loader.vector,he])

theorem reverse (a : Moves U x y) : Moves U.symm y x := by
  intro ψ
  have ha := a (U.symm ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at ha
  exact ha.symm

end Moves
end Install

namespace Bridge.Raw
attribute [local irreducible] exchange
open Install
variable (d : WidePort.Bus p n) (h : Tape p) (T : Table p)

theorem logical_row (x : Register p n) (reset : x.1.2.1 = blank p)
    (valid : ∃ a, x.2 ∘ d.addr = privateAddr p a)
    (ψ : State (Space p n)) :
    gate h T (run (code d)) ψ (empty p,x) =
      ψ (empty p,x.1,d.update (WidePort.specification h) x.2) := by
  obtain ⟨⟨u,b,y⟩,r⟩ := x
  change b = blank p at reset
  subst b
  obtain ⟨a,ha⟩ := valid
  change r ∘ d.addr = privateAddr p a at ha
  let v := work d r
  have move := raw_move d.reply v (fits d r) u (blank p) h T
  have route : v y ∘ d.addr = privateAddr p a := (address d r y).trans ha
  have act : gate h T (run (code d)) ψ (empty p,(u,blank p,y),v (r ∘ d.reply)) =
      ψ (empty p,(u,blank p,y),v (QROM.wordXor (r ∘ d.reply) (privateCode p (h a)))) := by
    rw [code,lookupH,run_append,run_append,LinearIsometryEquiv.trans_apply,move,
      LinearIsometryEquiv.trans_apply,invokeH_clean h T _ d.addr a _ _ _ route,move]
  unfold v at act
  rw [start] at act
  change _ = ψ (empty p,(u,blank p,y),d.update (WidePort.specification h) r)
  rw [WidePort.Bundle.update,ha,WidePort.specification,(privateAddr p).injective.extend_apply]
  exact act

def reply (x : Register p n) : Register p n := (x.1,d.update (WidePort.specification h) x.2)

theorem logical_reply (x : Register p n) (reset : x.1.2.1 = blank p)
    (valid : ∃ a, x.2 ∘ d.addr = privateAddr p a) :
    Moves (gate h T (run (code d))) (empty p,x) (empty p,reply d h x) := by
  intro ψ
  have ok : ∃ a, (reply d h x).2 ∘ d.addr = privateAddr p a := by
    obtain ⟨a,ha⟩ := valid
    exact ⟨a,(d.stable (WidePort.specification h) x.2).trans ha⟩
  rw [logical_row d h T (reply d h x) reset ok]
  simp only [reply,d.twice]

theorem tape_reply (x : Register p n) :
    Moves (WidePort.tapeGate d h) x (reply d h x) := by
  intro ψ
  rw [WidePort.tapeGate,WidePort.Bundle.apply_gate]
  simp only [reply,d.twice]

theorem actual_reply (coin : Coins p q) (x : Register p n)
    (valid : ∃ a, x.2 ∘ d.addr = privateAddr p a) :
    Moves ((compile coin (code d)).run T) (empty p,x)
      (empty p,reply d (PrivateCoins.eval coin) x) := by
  apply Moves.along _ (realizes d coin T)
  intro ψ
  have ok : ∃ a, (reply d (PrivateCoins.eval coin) x).2 ∘ d.addr = privateAddr p a := by
    obtain ⟨a,ha⟩ := valid
    exact ⟨a,(d.stable (WidePort.specification (PrivateCoins.eval coin)) x.2).trans ha⟩
  rw [WideRead.coded_reply coin d _ ok ψ]
  exact tape_reply d _ x ψ

end Bridge.Raw
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

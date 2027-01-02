import AddressBridge
import FreeDetectBoard
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}
attribute [local irreducible] exchange
open Physical.Suffix (high low)


theorem raw_move (dst : Fin (p.secBytes*8) ↪ Fin w)
    (v : Bits (p.secBytes*8) → Bits w) (hv : Fits v dst) (u : PortT p)
    (a : Figure5QuantumCPA.Addr p) (h : Tape p) (T : Table p) (ψ : State (Space p w))
    (x y : Bits (p.secBytes*8)) :
    gate h T (run (exchange (hashRouter p) dst)) ψ (empty p,(u,a,x),v y) =
      ψ (empty p,(u,a,y),v x) :=
  exchange_at (hashRouter p) dst v hv (a,u) h T ψ (empty p) x y

/-- The work register at the reply pins ranges over all possible words.
The address does not change when the reply is temporarily exchanged. -/
theorem raw_at (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w)
    (v : Bits (p.secBytes*8) → Bits w) (ok : Fits v dst) (c : Coins p q)
    (T : Table p) (s : State (Space p w)) (u : PortT p) (b : Figure5QuantumCPA.Addr p)
    (x y : Bits (p.secBytes*8)) :
    (compile c (lookupH src dst)).run T s (empty p,(u,b,x),v y) =
      s (empty p,(u,b,x),v (QROM.wordXor y
        (WidePort.answer c (v x ∘ src)))) := by
  have a : (compile c (exchange (hashRouter p) dst)).run T =
      gate (PrivateCoins.eval c) T (run (exchange (hashRouter p) dst)) := by
    rw [compiled_exchange];rfl
  have move := raw_move dst v ok u b (PrivateCoins.eval c) T
  rw [lookupH,compile_append,compile_append,a]
  simp only [LinearIsometryEquiv.trans_apply, move]
  rw [empty,compileH_at]
  have clean (x : Bits (bits p)) : QROM.wordXor (fun _ => false) x = x :=
    funext fun _ => Bool.false_xor _
  rw [clean]
  exact move s _ _

namespace Raw
variable (d : WidePort.Bus p n)

def code : List (Instr p n) := lookupH (p:=p) d.addr d.reply
variable (x : Bits n)
def work (y : Bits (p.secBytes*8)) : Bits n := Function.extend d.reply y x

theorem frame (y : Bits (p.secBytes*8)) (i : Fin n) (off : ∀ j, i ≠ d.reply j) :
    work d x y i = x i :=
  Function.extend_apply' _ _ _ (not_exists.mpr (fun j => (off j).symm))

theorem fits : Fits (work d x) d.reply where
  target y j := d.reply.injective.extend_apply y x j
  frame y z i off := (frame d x y i off).trans (frame d x z i off).symm

theorem start : work d x (x ∘ d.reply) = x := by
  funext j
  by_cases h : ∃ i, d.reply i = j
  · obtain ⟨i,rfl⟩ := h
    exact d.reply.injective.extend_apply _ _ _
  exact frame d x _ j fun i he => not_exists.mp h i he.symm

theorem address (b : Bits (p.secBytes*8)) : work d x b ∘ d.addr = x ∘ d.addr :=
  funext fun i => frame d x _ _ (d.apart i)

/-- Private raw bus instruction on every input including off-code
addresses and arbitrary, possibly entangled header contents. -/
theorem realizes (c : Coins p q) (T : Table p) :
    Along (Prod.mk (empty p)) (WidePort.privateGate d c) ((compile c (code d)).run T) := by
  rintro s t eq ⟨⟨u,a,b⟩,r⟩
  have m := raw_at d.addr d.reply (work d r) (fits d r) c T t u a b (r ∘ d.reply)
  rw [start,address] at m
  exact m.trans (eq ((u,a,b),d.update (WidePort.answer c) r))

theorem price (q : ℕ) :
    (code d).length = 6*(p.secBytes*8) + 2*bits p + 1 ∧
    charge q (code d) ≤ 6*(p.secBytes*8) + 2*bits p + queryWork q (bits p) := by
  refine ⟨lengthH d.addr d.reply,?_⟩
  rw [code,chargeH]
  exact Nat.add_le_add_left (hash_cost p q) _

end Raw
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge

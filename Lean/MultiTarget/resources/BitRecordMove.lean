import QOwner
import BitRecordResponse
import BitRecordSave

/-! Gate-level middle step and resource accounting for the response processor.
The two selected-user inputs are routed and erased by two one-hot lookups
each. Address preparation uses the separate private-address port. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion PrivateCoins
open Figure5LimitedEncoding (basis bits)
open QuantumLimitedBitCost (reversibleGates)
open QuantumPuncture Structural.Control Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H : Type} {u q : ℕ}

def mid (h : H) (t r : Buf p) :=
  frame h t (fun _ : Fin 1 => r) (fun _ => false)

/-- The same linear-size circuit implements the transposition on a
one-word target. This is the processor's only non-XOR instruction. -/
theorem transfer [Fintype H] (h : H) (t r : Buf p)
    (ψ : State (Core H (span (width p) (width p) 1))) :
    chain (code H (input (width p)) (0 : Fin 1)) ψ
      (mid (p:=p) h t (Equiv.swap (vacant p) t r)) = ψ (mid (p:=p) h t r) := by
  have eq (s : Buf p) : Function.update (fun _ : Fin 1 => r) 0 s = (fun _ => s) := by
    funext i; rw [Subsingleton.elim i 0,Function.update_self]
  have g := action (input (width p)) (0 : Fin 1) h t (fun _ => r) ψ
  dsimp only at g
  rw [render_input,eq] at g
  exact g

/-- Each user lookup receives the actual one-hot user. The output of the
XOR reversal is the all-zero word, also on an arbitrary superposition. -/
theorem routed (f : Fin u → Field p) (i : Fin u) :
    let load := Owner.mux (fun j => privateCode p (f j)) (Owner.hot i) (List.finRange u)
    load (vacant p) = privateCode p (f i) ∧
    load (load (vacant p)) = vacant p := by
  intro load
  simp only [load,Owner.mux_eq,QROM.wordXor_cancel,and_true]
  funext j
  simp [QROM.wordXor,vacant]

def work (users w addr q route : ℕ) :=
  4*users*w + 4*(queryWork q addr + route) + 2*w + gateBound w

def space (users w addr q route : ℕ) :=
  users + users*(w+w) + seedBits q addr + 6*w + addr + route + (12*w+12) + queryWork q addr

/-- Local resource bounds from the operation trace. The address routing
tariffs receive the costs of preparing and clearing one serialized address.
Space includes the user selector, both input banks, coins, two routed
words, two private temporaries, reply, port answer and port address.
Ciphertext and selection are additional read-only inputs. -/
theorem measured (p : Profile) (users q route routeScratch : ℕ) :
    let w := width p
    let a := bits p
    let hash := 2 * reversibleGates (basis p) (2*q) + w
    let transferCost := cost (portWidth p) (code (Header p) (input w) (0 : Fin 1))
    4*users*w + (program.map (tariff w hash route transferCost)).sum ≤
      work users w a q route ∧
    users + users*(w+w) + seedBits q a + 6*w + a + routeScratch + aux w +
      Horner.scratch p (2*q) ≤ space users w a q routeScratch := by
  intro w a hash transferCost
  rw [(count w hash route transferCost).2,aux_eq]
  have hm : transferCost ≤ gateBound w :=
    (budget_ok (Header p) (input w) (0 : Fin 1) (portWidth p)).2
  have hh : hash ≤ queryWork q a := hash_cost p q
  have hs : Horner.scratch p (2*q) ≤ hash := by
    have h := Horner.scratch_bound p (2*q)
    unfold hash
    omega
  unfold work space
  omega

/-- The exact private response matches the `response` code in the source
dispatcher when the digest and fallback banks and the two private fields of
the view are those supplying the processor. -/
theorem branch (h : Tape p) (b r : Field p) {c : ℕ}
    (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (pre : V.tables.pre = fun a => h (.inr (.inl a)))
    (final : V.tables.final = fun a => h (.inr (.inr a)))
    (i : Fin u) (ct : Body p) (s : Salt p) (a : Option (Derive p)) (ψ : State (Reg p)) :
    let x : Input p := (V.pk i,V.tables.fallback i,ct,s,a)
    let y := SeedOnly.response V.tables V.pk i ct s a
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (perm h b) ψ
      (clean x b (Equiv.swap b y r)) = ψ (clean x b r) := by
  have eq : tables h V.tables.fallback = V.tables := by
    unfold tables
    rw [←pre,←final]
  have h₀ := coherent h b r V.pk V.tables.fallback i ct s a ψ
  rw [eq] at h₀
  exact h₀

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply

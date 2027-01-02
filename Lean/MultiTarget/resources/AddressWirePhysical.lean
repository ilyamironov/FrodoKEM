import AddressWireInvoke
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

/-! Runtime implementation. The private request is the measured
Horner sweep, copy and reverse sweep on the raw input. The public
request exposes its tagged seed through a self-inverse Fredkin network. -/

def rawHash (c : Coins p q) : Unitary (Space p w) :=
  let f := fun z : Space p w =>
    (z.1,(z.2.1.1,z.2.1.2.1,QROM.wordXor z.2.1.2.2 (WidePort.answer c z.1.2)),z.2.2)
  have hf : Function.Involutive f := by intro z; simp [f,QROM.wordXor_cancel]
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk f f hf hf)

variable (c : Coins p q) (T : Table p) (ψ : State (Space p w))

def physical : Instr p w → Shared.Circuit p (Space p w)
  | .queryH => .fixed (rawHash c)
  | g => g.lower.lower (PrivateCoins.eval c)

def compile : List (Instr p w) → Shared.Circuit p (Space p w)
  | [] => .fixed (LinearIsometryEquiv.refl ℂ _)
  | g::gs => .seq (physical c g) (compile gs)

theorem compile_append (xs ys : List (Instr p w)) :
    (compile c (xs ++ ys)).run T = ((compile c xs).run T).trans ((compile c ys).run T) := by
  induction xs with
  | nil => ext v i; rfl
  | cons g gs ih =>
    rw [List.cons_append,compile,Shared.Circuit.run,ih]
    ext v i
    rfl

theorem compiled_transfers (port : Fin n → Pin p) (src : Fin n → Fin w) (js : List (Fin n)) :
    compile c (transfers port src js) = (run (transfers port src js)).lower (PrivateCoins.eval c) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change Shared.Circuit.seq _ (compile c (transfers port src js)) = _
    rw [ih]
    rfl

theorem compiled_legacy (xs : List (Op p w)) :
    compile c (xs.map Instr.legacy) = ((block xs).reserve (Bus p)).lower (PrivateCoins.eval c) := by
  induction xs with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,compile,ih];rfl

theorem clean_private (x : Bits (keyBits p)) (y : Bits (bits p))
    (u : PortT p) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) (r : Bits w) :
    let m := WidePort.machine c y b
    (physical c Instr.queryH).run T ψ ((x,y),(u,a,b),r) = ψ ((x,y),(u,a,m.1.1),r) ∧
    m.1.2 = 0 ∧ m.2 = 2*reversibleGates (basis p) (2*q) + p.secBytes*8 ∧
    m.2 ≤ queryWork q (bits p) ∧ Horner.scratch p (2*q) ≤ queryWork q (bits p) := by
  intro m
  obtain ⟨answer,price⟩ := WidePort.measured c y b
  have scratch := Horner.scratch_bound p (2*q)
  have cost := hash_cost p q
  unfold m
  rw [answer,price]
  exact ⟨rfl,rfl,rfl,cost,by omega⟩

theorem private_match (s : Figure5QuantumCPA.Addr p) (x : Bits (keyBits p))
    (u : PortT p) (b : Bits (p.secBytes*8)) (r : Bits w) :
    (physical c Instr.queryH).run T ψ ((x,privateAddr p s),(u,blank p,b),r) =
      gate (PrivateCoins.eval c) T (privateHash p w) ψ ((x,privateAddr p s),(u,blank p,b),r) := by
  rw [private_ok,← WidePort.answer_ok]
  rfl

theorem clean_shared (h : Tape p) (x : Bits (keyBits p)) (y : Bits (bits p))
    (a : Shared.Address p) (b : Bits (rowBits p)) (v : PortH p) (r : Bits w) :
    let z := WidePort.Switch.receive p x
    gate h T (shared p w) ψ ((x,y),((a,b),v),r) =
      ψ ((x,y),((a,QROM.wordXor b (publicCode p (Shared.read T z.1))),v),r) ∧
    WidePort.Switch.send p z = x ∧
    2*WidePort.Switch.pattern.length*(8*p.seedSEBytes) = 6*(8*p.seedSEBytes) := by
  intro z
  have clean : WidePort.Switch.address p z = x := (WidePort.Switch.address p).apply_symm_apply x
  have act := shared_at h T ψ z.1 z.2 y a b v r
  rw [Prod.mk.eta,clean] at act
  exact ⟨act,clean,rfl⟩

theorem compileT (src : Fin (keyBits p) → Fin w) :
    compile c (invokeT src) = (run (invokeT src)).lower (PrivateCoins.eval c) := by
  have eq (js : List (Instr p w)) (ok : ∀ g ∈ js, g ≠ .queryH) :
      compile c js = (run js).lower (PrivateCoins.eval c) := by
    induction js with
    | nil => rfl
    | cons g gs ih =>
      have ne := ok g List.mem_cons_self
      rw [compile,run,Program.lower,ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
      cases g <;> first | rfl | contradiction
  apply eq
  intro g hg e
  subst g
  simp [invokeT,routeT,transfers] at hg

theorem compileH_at (src : Fin (bits p) → Fin w) (x : Bits (keyBits p)) (y : Bits (bits p))
    (u : PortT p) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) (r : Bits w) :
    (compile c (invokeH src)).run T ψ ((x,y),(u,a,b),r) =
      ψ ((x,y),(u,a,QROM.wordXor b (WidePort.answer c (QROM.wordXor y (r ∘ src)))),r) := by
  have eq : (compile c (routeH (p:=p) src)).run T =
      gate (PrivateCoins.eval c) T (run (routeH src)) := by
    unfold routeH
    rw [compiled_transfers]
    rfl
  rw [invokeH,compile_append,compile_append,LinearIsometryEquiv.trans_apply,
    eq,routeH_at,LinearIsometryEquiv.trans_apply]
  change gate (PrivateCoins.eval c) T (run (routeH src)) ψ
    ((x,QROM.wordXor y (r ∘ src)),(u,a,QROM.wordXor b
      (WidePort.answer c (QROM.wordXor y (r ∘ src)))),r) = _
  rw [routeH_at,QROM.wordXor_cancel]

theorem compileH_ok (src : Fin (bits p) → Fin w) (s : Figure5QuantumCPA.Addr p)
    (u : PortT p) (b : Bits (p.secBytes*8)) (r : Bits w) (ok : r ∘ src = privateAddr p s) :
    (compile c (invokeH src)).run T ψ (empty p,(u,blank p,b),r) =
      gate (PrivateCoins.eval c) T (run (invokeH src)) ψ (empty p,(u,blank p,b),r) := by
  rw [invokeH_clean _ _ _ src s _ _ _ ok,empty,compileH_at,
    show QROM.wordXor (fun _ => false) (r ∘ src) = privateAddr p s from
      (funext fun _ => Bool.false_xor _).trans ok,WidePort.answer_ok]

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire

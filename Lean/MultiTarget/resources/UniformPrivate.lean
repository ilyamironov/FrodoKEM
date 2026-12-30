import UniformPorts

/-! Denotation of the two dedicated ports. The private answer wires are
the trailing binary coordinates of a reversible Horner evaluation. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open PrivateCoins Rewind Figure5LimitedEncoding QuantumLimitedBitCost
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q : ℕ}
open private Figure5LimitedEncoding.outputBytes Figure5LimitedEncoding.parts
  from SecurityProofs.Quantum.Figure5.LimitedEncoding

theorem decode_last (p : Profile) (x : Word (bits p)) (i : Fin (p.secBytes*8)) :
    privateCode p (decode p ((basis p).equivFun.symm x)) i =
    bit.symm (x (Fin.natAdd (extra p) i)) := by
  let y := (basis p).equivFun.symm x
  let last := fun j : Fin (p.secBytes*8) => (basis p).equivFun y (Fin.natAdd (extra p) j)
  change bit.symm (((Figure5LimitedEncoding.outputBytes p).symm ((Figure5LimitedEncoding.outputBytes p) last)) i) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg bit.symm
    (congrFun ((basis p).equivFun.apply_symm_apply x) (Fin.natAdd (extra p) i))

def hashBits (c : Coins p q) (a : Figure5QuantumCPA.Addr p) : Bits (p.secBytes*8) :=
  let x := fun i => bit (privateAddr p a i)
  let y := horner (basis p) x (fun i => (basis p).equivFun (c i))
  fun i => bit.symm (y (Fin.natAdd (extra p) i))

theorem private_answer (c : Coins p q) (a : Figure5QuantumCPA.Addr p) :
    privateCode p (eval c a) = hashBits c a := by
  funext i
  rw [← bit_eval p q c a]
  exact decode_last p _ i

theorem hash_apply (c : Coins p q) (T : Table p) (ψ : State (Register p w))
    (t : PortT p) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) (z : Bits w) :
    (((hash p w).lower (eval c)).run T) ψ ((t,a,b),z) =
      ψ ((t,a,QROM.wordXor b (hashBits c a)),z) := by
  rw [← private_answer]
  exact PrivateCoins.Program.xor_apply (viewH p w) (privateCode p) (eval c) ψ a b (t,z)

theorem expand_apply (T : Table p) (ψ : State (Register p w))
    (a : Shared.Address p) (b : Bits (rowBits p)) (h : PortH p) (z : Bits w) :
    ((expand p w).run T) ψ (((a,b),h),z) =
      ψ (((a,QROM.wordXor b (publicCode p (Shared.read T a))),h),z) :=
  Shared.query_apply (viewT p w) (publicCode p) T ψ a b (h,z)

theorem hash_cost (p : Profile) (q : ℕ) :
    2 * reversibleGates (basis p) (2*q) + p.secBytes*8 ≤ queryWork q (bits p) := by
  rw [← query_count]
  unfold bits
  omega

theorem expand_cost (p : Profile) (w : ℕ) :
    (expand p w).queries = 1 ∧ (expand p w).locals = 0 := ⟨rfl,rfl⟩


namespace Horner
open QuantumSparseStorage.Reversible
open private QuantumLimitedBitCost.wires from SecurityProofs.Quantum.Figure5.LimitedReversible

/-- Scratch for a single output bit of a Horner layer is returned clean. -/
theorem bit_clean (p : Profile) (x y c : Word (bits p)) (k : Fin (bits p)) (d : Bool) :
    ((clean (layer (basis p) k)).eval (QuantumLimitedBitCost.wires x y c)
      (d,(layout (layer (basis p) k)).zero)).2 = (layout (layer (basis p) k)).zero := by
  rw [clean_layer]

/-- All coordinates are computed into separate target bits. The work bits
of each clean subcircuit can be reused afterwards. -/
def stage (p : Profile) (x y c dst : Word (bits p)) : Word (bits p) :=
  fun k => bit (((clean (layer (basis p) k)).eval (QuantumLimitedBitCost.wires x y c)
    (bit.symm (dst k),(layout (layer (basis p) k)).zero)).1)

theorem stage_twice (p : Profile) (x y c dst : Word (bits p)) :
    stage p x y c (stage p x y c dst) = dst := by
  funext k
  simp [stage, clean_layer]

theorem stage_zero (p : Profile) (x y c : Word (bits p)) (k : Fin (bits p)) :
    stage p x y c 0 k = c k + (multiply (basis p) k).eval x y := by
  have z : bit.symm 0 = false := by decide
  simp [stage,clean_layer,multiply_correct,z]

abbrev Stack (p : Profile) (n : ℕ) := Fin n → Word (bits p)

def top (p : Profile) : {n : ℕ} → Stack p n → Word (bits p)
  | 0, _ => 0
  | _+1, s => s 0

def forward (p : Profile) (x : Word (bits p)) :
    {n : ℕ} → Stack p n → Stack p n → Stack p n
  | 0, _, s => s
  | _+1, c, s =>
    let r := forward p x (Fin.tail c) (Fin.tail s)
    Fin.cons (stage p x (top p r) (c 0) (s 0)) r

def reverse (p : Profile) (x : Word (bits p)) :
    {n : ℕ} → Stack p n → Stack p n → Stack p n
  | 0, _, s => s
  | _+1, c, s => Fin.cons (stage p x (top p (Fin.tail s)) (c 0) (s 0))
      (reverse p x (Fin.tail c) (Fin.tail s))

variable {n : ℕ}

theorem reverse_forward (p : Profile) (x : Word (bits p)) (c s : Stack p n) :
    reverse p x c (forward p x c s) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [forward,reverse,Fin.cons_zero,Fin.tail_cons,stage_twice,ih,Fin.cons_self_tail]

theorem value (p : Profile) (x : Word (bits p)) (c : Stack p n) :
    top p (forward p x c 0) = horner (basis p) x c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [forward,top,Fin.cons_zero,horner]
    change stage p x (top p (forward p x (Fin.tail c) 0)) (c 0) 0 k = _
    rw [ih,stage_zero]
    rfl

def run (p : Profile) (x : Word (bits p)) (c : Stack p n)
    (b : Bits (p.secBytes*8)) (s : Stack p n) : Bits (p.secBytes*8) × Stack p n :=
  let temp := forward p x c s
  let answer := fun i => bit.symm (top p temp (Fin.natAdd (extra p) i))
  (QROM.wordXor b answer, reverse p x c temp)

theorem run_clean (c : Coins p q) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) :
    run p (fun i => bit (privateAddr p a i)) (fun j => (basis p).equivFun (c j)) b 0 =
      (QROM.wordXor b (privateCode p (eval c a)), 0) := by
  simp only [run,reverse_forward,value,private_answer,hashBits]


/-- A costed pass. Each level writes one coordinate vector, either
before the tail for the reverse pass or after it for the forward pass. -/
def sweep (back : Bool) (p : Profile) (x : Word (bits p)) :
    {n : ℕ} → Stack p n → Stack p n → Stack p n × ℕ
  | 0, _, s => (s, 0)
  | _+1, c, s =>
    let r := sweep back p x (Fin.tail c) (Fin.tail s)
    let prev := if back then Fin.tail s else r.1
    (Fin.cons (stage p x (top p prev) (c 0) (s 0)) r.1,
      r.2 + layerCost (layer (basis p)))

theorem sweep_eq (back : Bool) (p : Profile) (x : Word (bits p)) (c s : Stack p n) :
    sweep back p x c s =
      (if back then reverse p x c s else forward p x c s, reversibleGates (basis p) n) := by
  induction n with
  | zero => cases back <;> simp [sweep,reverse,forward,reversibleGates]
  | succ n ih =>
    rw [sweep,ih]
    cases back <;> simp [reverse,forward,reversibleGates,Nat.succ_mul]

/-- Reserve a disjoint vector of output bits and a bank of clean
formula scratch at each level. Both passes reuse the same wires. -/
def scratch (p : Profile) (n : ℕ) :=
  n * ∑ k, ((layout (layer (basis p) k)).width + 1)

theorem scratch_bound (p : Profile) (n : ℕ) :
    scratch p n ≤ reversibleGates (basis p) n := by
  unfold scratch reversibleGates layerCost
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro k _
  rw [clean_cost,(compute_cost _).2]
  omega

def measured (p : Profile) (x : Word (bits p)) (c : Stack p n)
    (b : Bits (p.secBytes*8)) (s : Stack p n) : (Bits (p.secBytes*8) × Stack p n) × ℕ :=
  let f := sweep false p x c s
  let answer := fun i => bit.symm (top p f.1 (Fin.natAdd (extra p) i))
  let r := sweep true p x c f.1
  ((QROM.wordXor b answer, r.1), f.2 + p.secBytes*8 + r.2)

theorem measured_gates (p : Profile) (x : Word (bits p)) (c : Stack p n)
    (b : Bits (p.secBytes*8)) (s : Stack p n) :
    (measured p x c b s).2 = 2 * reversibleGates (basis p) n + p.secBytes*8 := by
  simp only [measured,sweep_eq]
  omega

theorem run_checked (c : Coins p q) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) :
    let z := measured p (fun i => bit (privateAddr p a i))
      (fun j => (basis p).equivFun (c j)) b 0
    z.1 = (QROM.wordXor b (privateCode p (eval c a)), 0) ∧
    z.2 ≤ queryWork q (bits p) ∧ scratch p (2*q) ≤ queryWork q (bits p) := by
  simp only [measured,sweep_eq,Bool.false_eq_true,↓reduceIte]
  have h := hash_cost p q
  have hs := scratch_bound p (2*q)
  exact ⟨run_clean c a b,by omega,by omega⟩

end Horner

/-- Realize the private port on every amplitude with the costed
forward-copy-reverse circuit and zero final scratch. -/
theorem hash_checked (c : Coins p q) (T : Table p) (ψ : State (Register p w))
    (t : PortT p) (a : Figure5QuantumCPA.Addr p) (b : Bits (p.secBytes*8)) (z : Bits w) :
    let r := Horner.measured p (fun i => bit (privateAddr p a i))
      (fun j => (basis p).equivFun (c j)) b 0
    (((hash p w).lower (eval c)).run T) ψ ((t,a,b),z) = ψ ((t,a,r.1.1),z) ∧
    r.1.2 = 0 ∧ r.2 ≤ queryWork q (bits p) ∧ Horner.scratch p (2*q) ≤ queryWork q (bits p) := by
  intro r
  obtain ⟨hr,fees⟩ := Horner.run_checked c a b
  refine ⟨?_,congrArg Prod.snd hr,fees⟩
  rw [hash_apply,← private_answer, show r.1 = _ from hr]

end
end Frodo.Security.SeedOnly.UniformGate

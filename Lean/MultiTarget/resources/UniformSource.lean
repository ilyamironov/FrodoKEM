import UniformLocalCost
import UniformPorts
import UniformInput

/-! A uniform, measured, single-lane source. A fixed alphabet emits one
physical instruction at a time. The only data-dependent transition skips
the following instruction based on a one-bit measurement. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

abbrev Aux (p : Profile) (w : ℕ) := PortT p × Bits (w+1)
abbrev Wires (p : Profile) (w : ℕ) := Parallel.Work p (Aux p w) 1
abbrev Frame (p : Profile) := PortT p × Figure5QuantumCPA.Addr p × QROM.Word (Figure5QuantumCPA.width p)
abbrev Act (p : Profile) (w u : ℕ) := Parallel.Program p (Aux p w) 1 u
abbrev Cipher (p : Profile) := Figure5MeasuredCCA.Cipher p

def frameWidth (p : Profile) :=
  keyBits p + rowBits p + (Figure5LimitedEncoding.bits p + Figure5QuantumCPA.width p)

def frameCode (p : Profile) : Frame p ↪ Bits (frameWidth p) :=
  pair (pair (publicAddr p) (Function.Embedding.refl _))
    (pair (privateAddr p) (Function.Embedding.refl _))

def view (p : Profile) (w : ℕ) : Wires p w ≃ Core (Frame p) (w+1) where
  toFun r := ((r.2.2.1,r.1 0,r.2.1 0),r.2.2.2)
  invFun r := (fun _ => r.1.2.1,fun _ => r.1.2.2,r.1.1,r.2)
  left_inv _ := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      funext i <;> rw [Subsingleton.elim i (0 : Fin 1)]
  right_inv _ := rfl

def viewShared (p : Profile) (w : ℕ) :
    Wires p w ≃ QROM.Basis (Shared.Address p)
      ((Fin 1 → Figure5QuantumCPA.Addr p) × (Fin 1 → QROM.Word (Figure5QuantumCPA.width p)) × Bits (w+1))
      (rowBits p) where
  toFun r := (r.2.2.1.1,r.2.2.1.2,r.1,r.2.1,r.2.2.2)
  invFun r := (r.2.2.1,r.2.2.2.1,(r.1,r.2.1),r.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def shared (p : Profile) (w : ℕ) : Shared.Circuit p (Wires p w) :=
  .lookup (H:=(Fin 1 → Figure5QuantumCPA.Addr p) × (Fin 1 → QROM.Word (Figure5QuantumCPA.width p)) ×
    Bits (w+1)) (b:=rowBits p) (viewShared p w) (publicCode p)

def localGate (l : Local (Frame p) (w+1)) : Unitary (Wires p w) :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (view p w)
  (e.trans l.run).trans e.symm

def blank (p : Profile) (w : ℕ) (b : Bool := false) : Wires p w :=
  (fun _ => .inr (.inl (Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0)),
    fun _ => fun _ => false, (.inl (Vector.replicate _ 0),fun _ => false),
    fun i => if i = 0 then b else false)

def lane (p : Profile) (w : ℕ) : Parallel.Layer p (Aux p w) 1 :=
  ⟨LinearIsometryEquiv.refl ℂ _,{0}⟩

theorem lane_count (p : Profile) (w : ℕ) : (lane p w).active.card = 1 := by
  simp [lane]

def replyWidth (p : Profile) :=
  1 + (8*(p.packedBytes 8 p.n + p.packedBytes 8 8) + (8*p.saltBytes+8*p.secBytes))

def challengeBits (r : Cipher p × Field p) : Bits (replyWidth p) :=
  Figure5QuantumCPA.pad _ (true :: ((Figure5Wire.fields p).body r.1.1 ++
    (Figure5Wire.field r.1.2 ++ Figure5Wire.field r.2)))

def decapBits : Option (Field p) → Bits (replyWidth p)
  | none => fun _ => false
  | some k => Figure5QuantumCPA.pad _ (true :: Figure5Wire.field k)

/-- Every data bit of a ciphertext has a typed classical latch position. -/
abbrev Position (p : Profile) :=
  (Fin 8 × Fin p.n × Fin p.d) ⊕ (Fin 8 × Fin 8 × Fin p.d) ⊕ (Fin p.saltBytes × Fin 8)

def latchWidth (p : Profile) := 8*(p.n*p.d) + (8*(8*p.d)+p.saltBytes*8)

def word {n : ℕ} (x : Bits n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn x)).cast (List.length_ofFn)

def ciphertext (bits : Position p → Bool) : Cipher p :=
  (⟨fun i j => (word (fun b => bits (.inl (i,j,b)))).toFin,
    fun i j => (word (fun b => bits (.inr (.inl (i,j,b))))).toFin⟩,
    Vector.ofFn fun i => UInt8.ofBitVec (word fun b => bits (.inr (.inr (i,b)))))

inductive Opcode (p : Profile)
  | home | target | left | right | user
  | x | cx | ccx | had | t | tdg
  | read (a : Frame p)
  | swap (a b : Frame p)
  | expand | transform | observe | challenge
  | decap (ct : Cipher p)
  | flipBit (pos : Position p)
  | clear | submit
  | load (i : Fin (replyWidth p))
  deriving Fintype

structure Cursors (p : Profile) (w u : ℕ) where
  target : Fin (w+1)
  left : Fin (w+1)
  right : Fin (w+1)
  user : Fin u
  reply : Bits (replyWidth p)
  skip : Bool
  latch : Position p → Bool

variable [NeZero u]

def start (p : Profile) (w u : ℕ) [NeZero u] : Cursors p w u :=
  ⟨0,0,0,0,fun _ => false,false,fun _ => false⟩

def step (T : Table p) (r : Cursors p w u) (k : Cursors p w u → Act p w u) :
    Opcode p → Act p w u
  | .home => k {r with target := 0, left := 0, right := 0, user := 0}
  | .target => k {r with target := r.target + 1}
  | .left => k {r with left := r.left + 1}
  | .right => k {r with right := r.right + 1}
  | .user => k {r with user := r.user + 1}
  | .x => .gate (localGate (.x r.target)) (k r)
  | .cx => .gate (localGate (.cx r.left r.target)) (k r)
  | .ccx => .gate (localGate (.ccx r.left r.right r.target)) (k r)
  | .had => .gate (localGate (.had r.target)) (k r)
  | .t => .gate (localGate (.t r.target)) (k r)
  | .tdg => .gate (localGate (.tdg r.target)) (k r)
  | .read v => .gate (localGate (.read v r.target)) (k r)
  | .swap v v' => .gate (localGate (.swap v v' r.target)) (k r)
  | .expand => .gate ((shared p w).run T) (k r)
  | .transform => .layer (lane p w) (k r)
  | .observe => .observe (fun z => blank p w (z.2.2.2 r.target))
      (fun z => k {r with skip := !(z.2.2.2 0)})
  | .challenge => .challenge r.user (fun z => k {r with reply := challengeBits z})
  | .decap ct => .decap r.user ct (fun z => k {r with reply := decapBits z})
  | .flipBit pos => k {r with latch := Function.update r.latch pos (!(r.latch pos))}
  | .clear => k {r with latch := fun _ => false}
  | .submit => .decap r.user (ciphertext r.latch) (fun z => k {r with reply := decapBits z})
  | .load i => if r.reply i then .gate (localGate (.x r.target)) (k r) else k r

def run (T : Table p) : List (Opcode p) → Cursors p w u → Act p w u
  | [], r => .done (Finset.univ.filter fun z => z.2.2.2 r.target)
  | a :: xs, r =>
    if r.skip then run T xs { r with skip := false }
    else step T r (run T xs) a

def strategy (p : Profile) (w u : ℕ) [NeZero u] (T : Table p)
    (code : (Fin u → Pub p) → List (Opcode p)) : Parallel.Strategy p (Aux p w) 1 u where
  initial _ := EuclideanSpace.single (blank p w false) 1
  unit _ := by simp
  play pk := run T (code pk) (start p w u)

/-- No machine receives oracle values, the size of another gate or the
halting certificate as advice. Unary width and clock limits are uniform. -/
structure Family (p : Profile) (u w : ℕ → ℕ) where
  code : ∀ n, (Fin (u n) → Pub p) → List (Opcode p)
  uniform : Uniform (fun _ => sourceInput) code
  widthGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (w n) true)
  boundGen : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (uniform.time n) true)

namespace Family
variable {users width : ℕ → ℕ} (a : Family p users width)

def strategy (n : ℕ) [NeZero (users n)] (T : Table p) :
    Parallel.Strategy p (Aux p (width n)) 1 (users n) :=
  Source.strategy p (width n) (users n) T (a.code n)

end Family
end
end Frodo.Security.SeedOnly.UniformGate.Source

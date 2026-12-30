import QWordGateOp
import QAssembler

/-! Assemble scalar arithmetic in the boot block. The reader fixes an
initial basis vector for complete experiments. The block theorems below
instead accept arbitrary caller data on every non-scratch wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic.Blocks
open Frodo.KEM (Profile)
open Frodo.Algebraic QuantumPuncture Figure5Expansion PrivateCoins Schedule
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 6500
set_option maxRecDepth 6000
set_option maxHeartbeats 120000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w d : ℕ}

/-- Work wire counts include two input words and an arbitrary output. -/
abbrev AddMap (d w : ℕ) := Fin (2*d+addScratch d+d) ↪ Fin w
abbrev MulMap (d w : ℕ) := Fin (2*d+mulScratch d+d) ↪ Fin w

inductive Command (w : ℕ)
  | add (d : ℕ) (e : AddMap d w)
  | mul (d : ℕ) (e : MulMap d w)

def gates (p : Profile) : Command w → List (Op p w)
  | .add d e => adder p d e
  | .mul d e => multiplier p d e

def slots : Command w → ℕ
  | .add d _ => 13*d
  | .mul d _ => 14*(d*d)+d

theorem gates_le (p : Profile) (c : Command w) : (gates p c).length ≤ slots c := by
  cases c with
  | add d e => exact (adder_length p d e).trans (addGates_eq d).le
  | mul d e => exact (multiplier_length p d e).trans (mulGates_eq d).le

/-- The unused final decision signal is wire zero. There are no oracle
segments and no decision gates in this wrapper. -/
def listing (p : Profile) (cs : List (Command (w+1))) : Assembler.Listing p w :=
  ⟨cs.flatMap (gates p),[],[],0⟩

def tokens (p : Profile) (cs : List (Command (w+1))) := Assembler.emit (listing p cs)

theorem parse_tokens (p : Profile) (cs : List (Command (w+1))) :
    parse w (tokens p cs) = Assembler.script (listing p cs) :=
  Assembler.parse_emit _

theorem tokens_le (p : Profile) (cs : List (Command (w+1))) :
    (tokens p cs).length ≤ (3*w+6)*((cs.map slots).sum+1) := by
  have len : (cs.flatMap (gates p)).length ≤ (cs.map slots).sum := by
    induction cs with
    | nil => exact le_rfl
    | cons c cs ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (gates_le p c) ih
  apply (Assembler.emit_le (listing p cs)).trans
  apply Nat.mul_le_mul_left
  simpa [Assembler.size,listing] using len

/-- Each operation has an injective placement and requires the selected
scratch wires clean. Different commands may reuse scratch and may take
previous outputs as inputs. Their common state is the whole work register. -/
inductive Step : Command w → Bits w → Bits w → Prop
  | add {d : ℕ} (e : AddMap d w) (r : Bits w) (x y out : Residue d) :
    Step (.add d e) (place e r (layout (addScratch d) x y out))
      (place e r (layout (addScratch d) x y (out ^^^ (x+y))))
  | mul {d : ℕ} (e : MulMap d w) (r : Bits w) (x y out : Residue d) :
    Step (.mul d e) (place e r (layout (mulScratch d) x y out))
      (place e r (layout (mulScratch d) x y (out ^^^ (x*y))))

inductive Trace : List (Command w) → Bits w → Bits w → Prop
  | nil (a : Bits w) : Trace [] a a
  | cons {c cs a b z} : Step c a b → Trace cs b z → Trace (c::cs) a z

theorem Trace.append {xs ys : List (Command w)} {a b z : Bits w}
    (h : Trace xs a b) (k : Trace ys b z) : Trace (xs++ys) a z := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

variable (h : Tape p) (T : Table p) (z : Header p)

theorem step_basis {c : Command w} {a b : Bits w} (e : Step c a b) :
    Assembly.gate h T (block (gates p c)) (ket z a) = ket z b := by
  cases e with
  | add e r x y out => exact adder_basis h T z e r x y out
  | mul e r x y out => exact multiplier_basis h T z e r x y out

theorem chain_basis {cs : List (Command w)} {a b : Bits w} (e : Trace cs a b) :
    Assembly.gate h T (block (cs.flatMap (gates p))) (ket z a) = ket z b := by
  induction e with
  | nil => rfl
  | cons s _ ih =>
    rw [List.flatMap_cons,block_append,step_basis h T z s,ih]

theorem tokens_basis {cs : List (Command (w+1))} {a b : Bits (w+1)} (e : Trace cs a b) :
    Assembly.gate h T (parse w (tokens p cs)).boot (ket z a) = ket z b := by
  rw [parse_tokens]
  exact chain_basis h T z e

def addTokens (p : Profile) (e : AddMap d (w+1)) := tokens p [.add d e]
def mulTokens (p : Profile) (e : MulMap d (w+1)) := tokens p [.mul d e]

theorem parse_add (p : Profile) (e : AddMap d (w+1)) :
    (parse w (addTokens p e)).boot = block (adder p d e) := by
  rw [addTokens,parse_tokens]
  simp [Assembler.script,listing,gates]

theorem parse_mul (p : Profile) (e : MulMap d (w+1)) :
    (parse w (mulTokens p e)).boot = block (multiplier p d e) := by
  rw [mulTokens,parse_tokens]
  simp [Assembler.script,listing,gates]

theorem addTokens_le (p : Profile) (e : AddMap d (w+1)) :
    (addTokens p e).length ≤ (3*w+6)*(13*d+1) := by
  simpa [addTokens,slots] using tokens_le p [.add d e]

theorem mulTokens_le (p : Profile) (e : MulMap d (w+1)) :
    (mulTokens p e).length ≤ (3*w+6)*(14*(d*d)+d+1) := by
  simpa [mulTokens,slots] using tokens_le p [.mul d e]

theorem addTokens_basis (e : AddMap d (w+1)) (r : Bits (w+1)) (x y out : Residue d) :
    Assembly.gate h T (parse w (addTokens p e)).boot
      (ket z (place e r (layout (addScratch d) x y out))) =
      ket z (place e r (layout (addScratch d) x y (out ^^^ (x+y)))) := by
  rw [parse_add]
  exact adder_basis h T z e r x y out

theorem mulTokens_basis (e : MulMap d (w+1)) (r : Bits (w+1)) (x y out : Residue d) :
    Assembly.gate h T (parse w (mulTokens p e)).boot
      (ket z (place e r (layout (mulScratch d) x y out))) =
      ket z (place e r (layout (mulScratch d) x y (out ^^^ (x*y)))) := by
  rw [parse_mul]
  exact multiplier_basis h T z e r x y out

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic.Blocks

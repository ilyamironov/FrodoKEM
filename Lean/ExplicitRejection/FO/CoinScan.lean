import FO.RunTape
import FO.BankXor
import FO.Hadamard

/-!
# Executing the local parts of a coin query

Read-only controls are held coherent. For a permutation we evaluate its
pullback on basis labels. For a reflection we run the elementary circuit
on a slice of the vector, using the clean encoding of the optional label.
-/
noncomputable section
namespace FO.Poly
open Rev
variable {M R C W : Type} {q ℓ : ℕ}

/-- Compute the label, use the response action, then clear the label.
The inverse address computation has the same input as the forward one. -/
def readUse [DecidableEq M] [DecidableEq C] (E : M → R → C) (c0 : C)
    (a : Probe M R W) (r : R) (t : Tape M R q) (w : W) :=
  let z := run (readTape q (a.addr w)) (t,fun _ => none,none)
  let y := if E (a.addr w) r = c0 then some r else z.2.2
  let v := a.withBlank.act y w
  (run (readTape q (a.addr v)) z, v)

theorem readUse_clean [DecidableEq M] [DecidableEq C] (E : M → R → C) (c0 : C)
    (a : Probe M R W) (r : R) (t : Tape M R q) (w : W) :
    readUse E c0 a r t w =
      ((t,fun _ => none,none), a.withBlank.act
        (if E (a.addr w) r = c0 then some r else findKey (a.addr w) (unpack t)) w) := by
  have h : ∀ y, a.addr (a.withBlank.act y w) = a.addr w := fun y => a.withBlank.fixed y w
  simp only [readUse, readTape_correct, h, readTape_clear]

def scanRead [DecidableEq M] [DecidableEq C] (q : ℕ) (E : M → R → C) (c0 : C)
    (a : Probe M R W) (r : R) (u : State M R W q) : State M R W q :=
  fun z => u (z.1, (readUse E c0 a r z.1.1.1 z.2).2)

theorem scanRead_eq [LinearOrder M] [DecidableEq C] (q : ℕ) (E : M → R → C) (c0 : C)
    (a : Probe M R W) :
    scanRead q E c0 a = bankActRead q (fun x y => E x y = c0) a := by
  funext r u z
  rw [scanRead, readUse_clean]
  by_cases h : E (a.addr z.2) r = c0 <;> simp [bankActRead, bankRead, Probe.withBlank,h]

def cellLabel : Option (Bits ℓ) → Hadamard.Physical ℓ
  | none => (false, bitsZero ℓ, bitsZero ℓ)
  | some y => (true, y, bitsZero ℓ)

def reflectRun (u : Vec (Option (Bits ℓ))) : Vec (Option (Bits ℓ)) :=
  fun y => Hadamard.physicalRun (Hadamard.elementary ℓ) (Hadamard.encode u) (cellLabel y)

lemma reflectRun_eq (u : Vec (Option (Bits ℓ))) : reflectRun u = reflectCell u := by
  funext y
  rw [reflectRun, Hadamard.physical_correct]
  cases y <;> simp [Hadamard.encode, cellLabel]

variable [LinearOrder M]
def runExchange (x : M) (b : Bank M R q) : Bank M R q :=
  let z := run (exchangeScan q x) (b.1, blankHistory M R q,b.2)
  (z.1, z.2.2)

lemma runExchange_eq (x : M) (b : Bank M R q) : runExchange x b = exchange x b := by
  simp only [runExchange, exchangeScan_correct]

/-- Conjugation by the permutation implemented by the two reversible
tape scans and the word swaps. The test uses the already loaded G reply. -/
def scanRot [DecidableEq C] (q : ℕ) (E : M → Bits ℓ → C) (c0 : C)
    (a : Probe M (Bits ℓ) W) (r : Bits ℓ) (u : State M (Bits ℓ) W q) :
    State M (Bits ℓ) W q := fun z =>
  let x := a.addr z.2
  if E x r = c0 then u z else
    let b := runExchange x z.1
    reflectRun (fun y => u (runExchange x (workCell b y), z.2)) b.1.2

theorem scanRot_eq [DecidableEq C] (q : ℕ) (E : M → Bits ℓ → C) (c0 : C)
    (a : Probe M (Bits ℓ) W) :
    scanRot q E c0 a = bankActRot q (fun x y => E x y = c0) a := by
  funext r u ⟨b,w⟩
  by_cases h : E (a.addr w) r = c0 <;>
    simp [scanRot, bankActRot, bankRot, gAddr, h, reflectRun_eq, runExchange_eq]

end FO.Poly

import FO.Model

noncomputable section
open scoped Classical
namespace FO
variable {M R C K W : Type}

/-- The challenger refuses the challenge ciphertext. All other inputs undergo
decryption and a fresh-encryption check against the same function table. -/
def explicitAns (E : M → R → C) (D : C → Option M) (c0 : C)
    (g : M → R) (H : M → K) (c : C) : Option K :=
  if c = c0 then none else
    if ∃ x, D c = some x ∧ E x (g x) = c then (D c).map H else none

inductive Gate (M R C K W : Type) [Fintype W] where
  | localOp (A : Vec W → Vec W) (h : Iso A)
  | coins (a : Probe M R W)
  | hash (a : Probe M K W)
  | decap (a : Probe C (Option K) W)

variable [Fintype W]

def Gate.isG : Gate M R C K W → Bool
  | .coins _ => true
  | _ => false
def Gate.isD : Gate M R C K W → Bool
  | .decap _ => true
  | _ => false
def Gate.isH : Gate M R C K W → Bool
  | .hash _ => true
  | _ => false
abbrev Program (M R C K W : Type) [Fintype W] := List (Gate M R C K W)

def rawGate (g : M → R) (H : M → K) (answer : C → Option K) :
    Gate M R C K W → Vec W → Vec W
  | .localOp A _ => A
  | .coins a => readW a g
  | .hash a => readW a H
  | .decap a => readW a answer

variable [Fintype R] [DecidableEq M]

/-- The common simulation template. No key is available to this function. -/
def simGate (test : M → Prop) (g : M → R) (H : M → K)
    (answer : DB M R → C → Option K) : Gate M R C K W → St M R W → St M R W
  | .localOp A _ => row A
  | .coins a => gOp test g a
  | .hash a => row (readW a H)
  | .decap a => readDB a answer

def exactGate (E : M → R → C) (D : C → Option M) (m : M) (c0 : C)
    (g : M → R) (H : M → K) : Gate M R C K W → St M R W → St M R W
  | .localOp A _ => row A
  | .coins a => gOp (· = m) g a
  | .hash a => row (readW a H)
  | .decap a => dOp E D m c0 H a

def execute {T I : Type} (s : List T) (L : T → Vec I → Vec I) (u : Vec I) : Vec I :=
  s.foldl (fun v t => L t v) u

end FO

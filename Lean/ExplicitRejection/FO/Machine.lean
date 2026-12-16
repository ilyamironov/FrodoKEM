import FO.Ops

/-! The machine explicitly stores the route, the tape reply and a control
bit. Each pulse is either an inherited operation, an ordinary XOR query, a
controlled reversible word operation, a verified scan, or a cell circuit.
Only the source operation can install a general isometry on the source register. -/
noncomputable section
namespace FO.Poly

inductive Pulse (M C W : Type) [Fintype W] (ℓ n : ℕ) where
  | source (A : Vec W → Vec W) (h : Iso A)
  | load (a : Probe M (Bits ℓ) W)
  | test (a : Probe M (Bits ℓ) W)
  | exchange (a : Probe M (Bits ℓ) W)
  | cell
  | read (a : Probe M (Bits ℓ) W)
  | act (a : Probe M (Bits ℓ) W)
  | preH (a : Probe M (Bits n) W)
  | callH (a : Probe M (Bits n) W)
  | postH (a : Probe M (Bits n) W)
  | route (a : Probe C (Option (Bits n)) W)
  | before (a : Probe C (Option (Bits n)) W)
  | query
  | after (a : Probe C (Option (Bits n)) W)

variable {M C W : Type} {ℓ n q : ℕ} [Fintype W]

def expand : Op M C W ℓ n → List (Pulse M C W ℓ n)
  | .source A h => [.source A h]
  | .load a => [.load a]
  | .reflect a => [.test a, .exchange a, .cell, .exchange a, .test a]
  | .reply a => [.test a, .read a, .act a, .read a, .test a]
  | .preH a => [.preH a]
  | .callH a => [.callH a]
  | .postH a => [.postH a]
  | .preD a => [.route a, .before a, .route a]
  | .callD a => [.route a, .query, .route a]
  | .postD a => [.route a, .after a, .route a]

def Pulse.isG : Pulse M C W ℓ n → Bool
  | .load _ => true
  | _ => false

def Pulse.isH : Pulse M C W ℓ n → Bool
  | .callH _ | .query => true
  | _ => false

abbrev Cache (M : Type) (ℓ : ℕ) := Option M × Option (Bits ℓ) × Bool
def clean (M : Type) (ℓ : ℕ) : Cache M ℓ := (none,none,false)
abbrev Core (M W : Type) (ℓ n q : ℕ) := HashLabel M (Bits ℓ) (Bits n) W q
abbrev Label (M W : Type) (ℓ n q : ℕ) := Cache M ℓ × Core M W ℓ n q

variable [Fintype M] [LinearOrder M] [DecidableEq C]

def flipFlag (b : Bool) (t : Bool) : Bool := if t then !b else b

omit [Fintype M] [LinearOrder M] [DecidableEq C] [Fintype W] in
lemma flip_twice (b t : Bool) : flipFlag (flipFlag b t) t = b := by cases t <;> simp [flipFlag]

/-- The scan history and the internal scratch of each cell and word
circuit are restored at the boundary of each pulse. The three cache fields
persist between pulses and are subject to a separate cleanup proof. -/
def pulse (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) :
    Pulse M C W ℓ n → Vec (Label M W ℓ n q) → Vec (Label M W ℓ n q)
  | .source A _ => onI (onI (onI (bankRow A)))
  | .load a => onI (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.load a)))
  | .test a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      u ((m,s,flipFlag b (decide (E (a.addr w) r = c0))),k,r,d,w)
  | .exchange a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      u ((m,s,b),k,r,if b then d else runExchange (a.addr w) d,w)
  | .cell => fun u ⟨j,k,r,d,w⟩ => if j.2.2 then u (j,k,r,d,w) else
      reflectRun (fun y => u (j,k,r,workCell d y,w)) d.1.2
  | .read a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      let y := (Rev.run (readScan (a.addr w) d.1.1) (fun _ => none,s)).2
      u ((m,y,b),k,r,d,w)
  | .act a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      u ((m,s,b),k,r,d,a.withBlank.act (if b then some r else s) w)
  | .preH a => onI (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.preH a)))
  | .callH a => onI (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.callH a)))
  | .postH a => onI (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.postH a)))
  | .route a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      let x := (Rev.run (routeScan E c0 (a.addr w) d.1.1) (fun _ => none,m)).2
      u ((x,s,b),k,r,d,w)
  | .before a => fun u z => u (z.1, onHashPair (beforeD a z.1.1) z.2)
  | .query => fun u z => u (z.1, onHashPair (queryD _ (bitsXor n) m0 H z.1.1) z.2)
  | .after a => fun u z => u (z.1, onHashPair (afterD (bitsZero n) a z.1.1) z.2)

end FO.Poly

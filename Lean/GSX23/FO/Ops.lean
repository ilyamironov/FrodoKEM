import FO.CoinScan
import FO.HashScan
import FO.BankTree
import FO.Duration

/-! A circuit language that retains the implementation of each step.
Only the source local operation carries a general isometry. It acts only on W.
The simulator's instructions are restricted to fixed constructions. -/
noncomputable section
namespace FO.Poly

inductive Op (M C W : Type) [Fintype W] (ℓ n : ℕ) where
  | source (A : Vec W → Vec W) (h : Iso A)
  | load (a : Probe M (Bits ℓ) W)
  | reflect (a : Probe M (Bits ℓ) W)
  | reply (a : Probe M (Bits ℓ) W)
  | preH (a : Probe M (Bits n) W)
  | callH (a : Probe M (Bits n) W)
  | postH (a : Probe M (Bits n) W)
  | preD (a : Probe C (Option (Bits n)) W)
  | callD (a : Probe C (Option (Bits n)) W)
  | postD (a : Probe C (Option (Bits n)) W)

variable {M C W : Type} {ℓ n : ℕ} [Fintype W]

def emit : Gate M (Bits ℓ) C (Bits n) W → List (Op M C W ℓ n)
  | .localOp A h => [.source A h]
  | .coins a => [.load a, .reflect a, .reply a, .reflect a, .load a]
  | .hash a => [.preH a, .callH a, .postH a]
  | .decap a => [.preD a, .callD a, .postD a]

variable [Fintype M] [LinearOrder M] [DecidableEq C]

/-- The meaning of an instruction as an operation with ordinary XOR interfaces.
The local coin operations run the reversible tape and Hadamard circuits.
The three D phases use the route computed by the reversible match circuit. -/
def lower (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C) :
    Op M C W ℓ n → XorGate M (Bits ℓ) (Bits n) (Bank M (Bits ℓ) q × W)
  | .source _ h => .localOp _ (onI_iso (onI_iso (bankRow_iso q h)))
  | .load a => .coins (fun i => a.addr i.2)
  | .reflect a => .localOp (onI (bankCtrl q (scanRot q E c0 a))) (by
      rw [scanRot_eq]
      exact onI_iso (bankCtrl_iso _ (fun _ => bankRot_iso q _)))
  | .reply a => .localOp (onI (bankCtrl q (scanRead q E c0 a))) (by
      rw [scanRead_eq]
      exact onI_iso (bankCtrl_iso _ (fun _ => bankRead_iso _ _)))
  | .preH a => .localOp _ (permute_iso (hashBefore (bankLiftHash q a)))
  | .callH a => .hash (bankLiftHash q a).addr
  | .postH a => .localOp _ (permute_iso (hashAfter (bitsZero n) (bankLiftHash q a)))
  | .preD a => .localOp _ (permute_iso (hashBefore (scanHashD q m0 E c0 a)))
  | .callD a => .hash (scanHashD q m0 E c0 a).addr
  | .postD a => .localOp _ (permute_iso (hashAfter (bitsZero n) (scanHashD q m0 E c0 a)))

theorem lower_emit (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (t : Gate M (Bits ℓ) C (Bits n) W) :
    (emit t).map (lower q m0 E c0) =
      bankCompile q _ (bitsXor n) _ (bitsXor ℓ) m0 E c0 t := by
  cases t with
  | localOp => rfl
  | hash => rfl
  | coins a =>
    simp only [emit, List.map_cons, List.map_nil, lower, scanRot_eq, scanRead_eq]
    rfl
  | decap a =>
    simp only [emit, List.map_cons, List.map_nil, lower, scanHashD_eq]
    rfl

theorem lower_tree (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (s : Tree (Gate M (Bits ℓ) C (Bits n) W) W) :
    relabel (lower q m0 E c0) (s.bindGates emit) =
      bankTree q _ (bitsXor n) _ (bitsXor ℓ) m0 E c0 s := by
  rw [relabel_bind]
  simp only [lower_emit, bankTree]

end FO.Poly

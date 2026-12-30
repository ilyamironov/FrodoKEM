import UniformExtract
import QMatrix

/-! Wire layout for the two body matrices. Concatenate their row-major
entries, taking each residue least significant bit first. The layout is
a reindexing of wires and needs no packing circuit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile
open Frodo.KEM (Profile)
open RowCheck (compareLive compareLive_eq)
set_option maxHeartbeats 420000
set_option maxRecDepth 5500

def bodyBits (p : Profile) := 8*p.n*p.d + 64*p.d

abbrev BodyWire (p : Profile) :=
  ((Fin 8 × Fin p.n) × Fin p.d) ⊕ ((Fin 8 × Fin 8) × Fin p.d)

/-- Static offsets for the two blocks, their cells and the bit within a cell. -/
def bodyWire (p : Profile) : BodyWire p ≃ Fin (bodyBits p) :=
  let left := (finProdFinEquiv (m := 8) (n := p.n)).prodCongr (Equiv.refl (Fin p.d))
  let right := (finProdFinEquiv (m := 8) (n := 8)).prodCongr (Equiv.refl (Fin p.d))
  ((left.trans finProdFinEquiv).sumCongr (right.trans finProdFinEquiv)).trans finSumFinEquiv

def bodyBit (p : Profile) (x : Body p) : BodyWire p → Bool
  | .inl ((i,j),k) => (BitVec.ofFin (x.B' i j)).getLsbD k
  | .inr ((i,j),k) => (BitVec.ofFin (x.C i j)).getLsbD k

def bodyCode (p : Profile) : Body p ↪ Bits (bodyBits p) where
  toFun x := fun i => bodyBit p x ((bodyWire p).symm i)
  inj' := by
    intro x y h
    have bits (i : BodyWire p) : bodyBit p x i = bodyBit p y i := by
      simpa only [Equiv.symm_apply_apply] using congrFun h (bodyWire p i)
    have a : x.B' = y.B' := by
      funext i j
      exact congrArg BitVec.toFin (BitVec.eq_of_getLsbD_eq
        (x := BitVec.ofFin (x.B' i j)) (y := BitVec.ofFin (y.B' i j))
        fun k hk => bits (.inl ((i,j),⟨k,hk⟩)))
    have b : x.C = y.C := by
      funext i j
      exact congrArg BitVec.toFin (BitVec.eq_of_getLsbD_eq
        (x := BitVec.ofFin (x.C i j)) (y := BitVec.ofFin (y.C i j))
        fun k hk => bits (.inr ((i,j),⟨k,hk⟩)))
    cases x; cases y; simp_all

theorem bodyCode_at (p : Profile) (x : Body p) (i : BodyWire p) :
    bodyCode p x (bodyWire p i) = bodyBit p x i := by
  change bodyBit p x ((bodyWire p).symm (bodyWire p i)) = _
  rw [Equiv.symm_apply_apply]

private theorem xor_bit {d : ℕ} (a b : Algebraic.Residue d) (k : ℕ) :
    (BitVec.ofFin (a ^^^ b)).getLsbD k =
      ((BitVec.ofFin a).getLsbD k ^^ (BitVec.ofFin b).getLsbD k) := by
  rw [←BitVec.getLsbD_xor]
  exact congrArg (fun x => x.getLsbD k) (congrArg BitVec.ofFin
    (BitVec.toFin_xor (BitVec.ofFin a) (BitVec.ofFin b))).symm

theorem bodyCode_xor (p : Profile) (x y : Body p) :
    bodyCode p (xorBody x y) = QROM.wordXor (bodyCode p x) (bodyCode p y) := by
  funext i
  obtain ⟨w,rfl⟩ := (bodyWire p).surjective i
  simp only [QROM.wordXor,bodyCode_at]
  rcases w with ⟨⟨i,j⟩,k⟩ | ⟨⟨i,j⟩,k⟩ <;> exact xor_bit _ _ _

noncomputable section

/-- A clean enable wire is set and cleared around the comparison. -/
def sameRun (p : Profile) (x y : Body p) (b : Bool) :=
  let en := !false
  let z := compareLive (bodyCode p x) (bodyCode p y) en b
  (z.1,!en,z.2.1,z.2.2.1,1+z.2.2.2+1)

def same (p : Profile) (x y : Body p) (b : Bool) := (sameRun p x y b).1

def sameGates (p : Profile) := 8*bodyBits p+3
def sameScratch (p : Profile) := bodyBits p+1

theorem same_clean (p : Profile) (x y : Body p) (b : Bool) :
    sameRun p x y b =
      (b ^^ decide (x = y),false,PortGate.blank _,bodyCode p x,sameGates p) := by
  simp only [sameRun,compareLive_eq,Bool.not_false,Bool.not_true,Bool.true_and,
    (bodyCode p).injective.eq_iff,sameGates]
  rw [show 1 + (8*bodyBits p+1) + 1 = 8*bodyBits p+3 by omega]

theorem same_eq (p : Profile) (x y : Body p) (b : Bool) :
    same p x y b = (b ^^ decide (x = y)) := by
  rw [same,same_clean]

theorem same_inv (p : Profile) (x y : Body p) (b : Bool) :
    same p x y (same p x y b) = b := by
  rw [same_eq,same_eq]
  simp

theorem same_cost (p : Profile) (x y : Body p) (b : Bool) :
    (sameRun p x y b).2.2.2.2 = sameGates p ∧
      Fintype.card (Fin (bodyBits p) ⊕ Unit) = sameScratch p := by
  rw [same_clean]
  simp [sameScratch]

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic

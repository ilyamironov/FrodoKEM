import PhysFlat
import PhysLayoutCost

/-! Output size of the straight-line monitor. Each decoded instruction
contributes one operation. The terminal test uses two more. The assembler
also serializes every unused probe and all its unary cursor offsets.
These bounds count tokens, independent of how the stream is generated. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5Expansion Simulation Source
open Frodo.KEM (Profile)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
variable {p : Profile} {w : ℕ}

theorem listing_size (p : Profile) (a q k : ℕ) (xs : List (Translate.Command w))
    (i : Fin (w+1)) :
    Assembler.size (listing p a q k xs i) = xs.length + 2 + q := by
  simp [Assembler.size,listing,List.map_replicate,Segment.size]
  exact decision_length _ _ _

def tokenBound (p : Profile) (w a q k len : ℕ) :=
  (3 * size p w a q k + 6) * (len + q + 3)

theorem tokens_le (p : Profile) (a q k : ℕ) (xs : List (Translate.Command w)) (i : Fin (w+1)) :
    (Assembler.emit (listing p a q k xs i)).length ≤ tokenBound p w a q k xs.length := by
  refine (Assembler.emit_le _).trans ?_
  rw [listing_size,tokenBound]
  exact Nat.mul_le_mul_left _ (by omega)

variable {work addr probes scratch len : ℕ → ℕ}

theorem size_poly (p : Profile) (hw : Poly work) (ha : Poly addr) (hq : Poly probes)
    (hk : Poly scratch) :
    Poly (fun n => size p (work n) (addr n) (probes n) (scratch n)) := by
  apply (allocated_poly p hw ha ((Poly.const 2).mul hq) (Poly.const 0) hk).of_le
  exact fun _ => Nat.le_succ _

theorem tokenBound_poly (p : Profile) (hw : Poly work) (ha : Poly addr) (hq : Poly probes)
    (hk : Poly scratch) (hl : Poly len) :
    Poly (fun n => tokenBound p (work n) (addr n) (probes n) (scratch n) (len n)) :=
  (((Poly.const 3).mul (size_poly p hw ha hq hk)).add (Poly.const 6)).mul
    ((hl.add hq).add (Poly.const 3))

theorem tokens_poly (p : Profile) (hw : Poly work) (ha : Poly addr) (hq : Poly probes)
    (hk : Poly scratch) (xs : ∀ n, List (Translate.Command (work n))) (i : ∀ n, Fin (work n+1))
    (hl : Poly fun n => (xs n).length) :
    Poly fun n => (Assembler.emit (listing p (addr n) (probes n) (scratch n) (xs n) (i n))).length :=
  (tokenBound_poly p hw ha hq hk hl).of_le fun _ => tokens_le ..

variable {users : ℕ → ℕ} (f : Family p users work)

/-- One uniform upper bound covers every public input that decodes. -/
def familyTokens (a : ℕ) (scratch : ℕ → ℕ) (n : ℕ) :=
  let t := f.uniform.time n
  tokenBound p (work n) a (t + t) (scratch n) t

theorem familyTokens_poly (a : ℕ) (hk : Poly scratch) : Poly (familyTokens f a scratch) :=
  let ht := f.uniform.polynomial
  tokenBound_poly p f.width_poly (Poly.const a) (ht.add ht) hk ht

theorem familyTokens_le (a : ℕ) (scratch : ℕ → ℕ) (n : ℕ) [NeZero (users n)]
    (pk : Fin (users n) → Pub p) (xs : List (Translate.Command (work n))) (i : Fin (work n+1))
    (ok : Translate.decode (f.code n pk) (start p (work n) (users n)) = some (xs,i)) :
    (Assembler.emit (listing p a (f.uniform.time n + f.uniform.time n) (scratch n) xs i)).length ≤
      familyTokens f a scratch n := by
  have h := (Translate.decode_ok (fun _ _ => Vector.replicate _ 0) _ _ _ _ ok).2.trans
    (f.uniform.length n pk)
  exact (tokens_le ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right h _) _))

theorem decoded_poly (a : ℕ) (hk : Poly scratch) [∀ n, NeZero (users n)]
    (pk : ∀ n, Fin (users n) → Pub p)
    (xs : ∀ n, List (Translate.Command (work n))) (i : ∀ n, Fin (work n+1))
    (ok : ∀ n, Translate.decode (f.code n (pk n)) (start p (work n) (users n)) = some (xs n,i n)) :
    Poly fun n => (Assembler.emit (listing p a (f.uniform.time n + f.uniform.time n)
      (scratch n) (xs n) (i n))).length :=
  (familyTokens_poly f a hk).of_le fun n => familyTokens_le f a scratch n _ _ _ (ok n)

end
end Frodo.Security.SeedOnly.UniformGate.Physical

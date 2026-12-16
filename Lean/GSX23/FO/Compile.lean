import FO.CompileG
import FO.CompileH

/-!
# Compile an entire circuit into the passive interface

The compilation takes a public encryption function and the challenge
ciphertext. The challenge message, key-generation randomness, secret key
and tables of the two external random oracles are not compiler inputs.
-/

noncomputable section
open scoped Classical
namespace FO

variable {I M R C K W : Type}

lemma mass_inject [Fintype R] [Fintype I] (r0 : R) (u : Vec I) :
    mass (inject0 r0 u) = mass u := by
  unfold mass
  rw [Fintype.sum_prod_type_right]
  simp [inject0, ite_pow]

lemma cut_inject (r0 : R) (win : I → Prop) (u : Vec I) :
    cut (fun z => win z.2) (inject0 r0 u) = inject0 r0 (cut win u) := by
  funext ⟨r,i⟩
  by_cases hi : win i <;> simp [cut, inject0, hi]

variable [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [Fintype W]

private def compileOne (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C) :
    Gate M R C K W → List (Passive M R K (Big M R W))
  | .localOp _ h => [.localOp _ (onI_iso (row_iso h))]
  | .coins a => compileG r0 xor (fun x r => E x r = c0) a
  | .hash a => compileH a
  | .decap a => compileD m0 E c0 a

def compile (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C)
    (s : Program M R C K W) : List (Passive M R K (Big M R W)) :=
  s.flatMap (compileOne r0 xor m0 E c0)

private lemma compile_one (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C)
    (t : Gate M R C K W) (g : M → R) (H : M → K) (u : St M R W) :
    execute (compileOne r0 xor m0 E c0 t) (passiveGate g H) (inject0 r0 u) =
      inject0 r0 (simGate (fun x => E x (g x) = c0) g H (publicAns E c0 H) t u) := by
  cases t with
  | localOp _ h => exact onI_inject r0 (row_iso h) u
  | coins a => exact compileG_correct r0 xor (fun x r => E x r = c0) a g H u
  | hash a => exact compileH_correct a r0 g H u
  | decap a => exact compileD_correct m0 E c0 a r0 g H u

/-- Exact equality of amplitudes, including restoration of the clean register. -/
theorem compile_correct (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C)
    (s : Program M R C K W) (g : M → R) (H : M → K) (u : St M R W) :
    execute (compile r0 xor m0 E c0 s) (passiveGate g H) (inject0 r0 u) =
      inject0 r0 (execute s (simGate (fun x => E x (g x) = c0) g H (publicAns E c0 H)) u) := by
  induction s generalizing u with
  | nil => rfl
  | cons t s ih =>
    have h := compile_one r0 xor m0 E c0 t g H u
    simp only [execute] at h
    simp only [compile, List.flatMap_cons, execute, List.foldl_append, List.foldl_cons, h]
    exact ih _

theorem compile_g (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C)
    (s : Program M R C K W) :
    (compile r0 xor m0 E c0 s).countP Passive.isG = 2 * s.countP Gate.isG := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    unfold compile at *
    simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
    cases t <;> simp [compileOne, compileG_g, compileH_g, compileD_g, Passive.isG, Gate.isG]
    omega

theorem compile_h (r0 : R) (xor : CoinXor R r0) (m0 : M) (E : M → R → C) (c0 : C)
    (s : Program M R C K W) :
    (compile r0 xor m0 E c0 s).countP Passive.isH = s.countP Gate.isH + s.countP Gate.isD := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    unfold compile at *
    simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
    cases t <;> simp [compileOne, compileG_h, compileH_h, compileD_h,
      Passive.isH, Gate.isH, Gate.isD] <;> omega

end FO

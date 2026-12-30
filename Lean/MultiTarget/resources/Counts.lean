import QuantumTime

/-! Coefficients in the report, including the reversible cleanup cost. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Meter
open Public Public.Work
set_option maxHeartbeats 400000

/-- One initial permutation and a final output XOR in addition to the
actual schedule. This counts full matrices, before gate synthesis. -/
theorem matrix_count (mode : Mode) (j : Fin (draws mode)) :
    (trace j.val).length + 2 ≤ 4 * draws mode - 1 := by
  have h (i : ℕ) : (trace i).length = 4*i + 1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [trace, List.length_append, ih, List.length_cons, List.length_nil]; omega
  rw [h]
  omega

/-- The total charge as a linear combination of primitive costs.
The pricing counts both computing a match and cleaning its scratch. -/
theorem coefficients (f : Front) (r : Rates) (u N P A B t : ℕ) (mode : Mode) :
    let passes := 2 * draws mode - 1
    let visits := 2 * t * passes
    limit (f.total u N P A B mode) r t (2*N) mode =
      f.publicInput + u*f.fallback + P*f.digestEntry + A*f.derivationEntry + B*f.finalEntry +
      2*N*f.message + N*f.leftRight + N*f.salt + N*f.pad + N*f.key + f.build +
      (match mode with | .once => 0 | .amplified _ _ => f.sampleIndex) + f.finish +
      passes*(r.prepare + r.decision) + visits*(r.probePrepare + r.reference + r.flag) +
      2*visits*r.generate + 2*(2*N*visits)*r.compare + (draws mode-1)*(r.hit + r.initial) := by
  cases mode <;> dsimp only [limit, Front.total, Front.slots, Rates.probe] <;> ring

/-- The largest slot count in Table 4, using the full worst-case bucket.
The comparison count is before uncomputation. -/
theorem largest_row :
    let t : ℕ := 3 * 2^64 + 2^64
    let N : ℕ := 2^32 * 2^64
    let L : ℕ := 12148002000
    (L-1)^2 < 2*t ∧ 2*t ≤ L^2 ∧ 2*L-1 = 24296003999 ∧
      2 * (t * (2*N)) = 2^164 ∧
      (2*L-1) * 2 * (t * (2*N)) = 24296003999 * 2^164 := by
  decide

end Frodo.Security.QuantumPuncture.Rewind.Meter

import SecurityProofs.Classical.Figure5.ClassicalGenCCA
import SecurityProofs.Classical.Figure5.TightOneCCA
import SecurityProofs.Classical.Figure5.TightMultiCCA
import SecurityProofs.AppendixC.Theorem1TightEq3
import SecurityProofs.AppendixC.Theorem1TightFrodo
import SecurityProofs.Quantum.MultiLimitedTester
import SecurityProofs.Quantum.Figure5.SingleUserLWE
import SecurityProofs.Quantum.Figure5.MultiParallelCPA
import SecurityProofs.Quantum.Figure5.CountThreshold
import SecurityProofs.PKE.Theorem3RectangularLWE
import SecurityProofs.PKE.Theorem3MultiUser
import SecurityProofs.PKE.Theorem4ReductionWork
import SecurityProofs.PKE.Theorem4BitReduction
import SecurityProofs.Lattice.DecisionOracle.ClosedDecoder
import SecurityProofs.Lattice.Remark3DGS
import SecurityProofs.Lattice.Theorem5EndToEnd
import SecurityProofs.Additional.RobustnessBinding
import SecurityProofs.Additional.HonestCollision
import SecurityProofs.Additional.Anonymity
import SecurityProofs.Shared.ReductionComplexity

/-! # Security reductions for ePrint 2025/1861

The exports below separate reductions on Figure 5 from different games,
conditional transfers and component-wise resource estimates. See
SECURITY-CLAIMS.md for model assumptions and numerical limits. -/
namespace Frodo.Security.Paper

/-! Classical adaptive Figure 5 in the ideal model uses decoded Gen
and expansion queries and three independent transform hashes. The
column and row reductions use explicit testers. Full-table sampling
has no proved efficient implementation here.

The same-law tagged result uses G(m,salt) and F(pk,m,ct). It is a
tagged U step over an untagged ST. Its two tests are the solver's
recovery and overlap tests. -/
namespace Theorem1
export Figure5TightOneCCA (one one_finite mixed_le_normal normal_le_uniform)
export Figure5TightMultiCCA (many many_finite)
export Theorem1TightEq3 (tight_eq3_same_law)

/-! These statements assume a finite-coin FrodoRealization. No concrete
profile has been supplied with such a realization here. -/
namespace Realization
export Theorem1TightFrodo (indCPA_eq_realMulti tight_frodo_cca_same_law_matrix_lwe
  tight_frodo_cca_profile_uniform_secret)
end Realization

/-! A common product-tape representation in both worlds is an input.
The application to a concrete change of encryption noise remains open. -/
namespace Conditional
export Theorem1TightEq3 (tight_eq3_distribution_switch)
export Theorem1TightFrodo (tight_frodo_cca_eq3_matrix_lwe)
end Conditional
end Theorem1

/-! The extended coherent interface includes Gen and both expansion
tags. The count-based bound reaches the trivial range already at
2^30 combined hash queries for the 640 level. -/
namespace Theorem2
export Figure5QuantumSingleUser (one_to_lwe quantumLweBound_gt_one quantumLweBound_gt_one_640 count_bound_trivial)
export Figure5QuantumMultiUser (multi_ext_to_lwe multi_ext_to_lwe_sum slotBound_gt_one multi_sum_gt_one)

/-! These controllers see G₁, G₂ and F only. The shared expansion table
is hidden from the adversary and available to the reduction. -/
namespace Restricted
export QuantumMultiSecurity (fair_limited_tester completed_random_tester)
end Restricted

/-! Slot programming defines the CPA game even when inputs repeat.
The separate LWE monitor uses uniform designs and a dummy matrix seed.
There is no composed seeded Figure 5 CPA-to-LWE claim here. -/
namespace Programmed
export Figure5MultiParallelCPA (multi_parallel_cpa_bound multi_parallel_cpa_salted_eq4)
end Programmed
namespace UniformMonitor
export Figure5MultiParallelCPA (multi_parallel_monitor_to_matrix_lwe
  multi_parallel_monitor_to_uniform_secret_lwe)
end UniformMonitor
end Theorem2

/-! Random-design PKE IND-CPA to decision LWE:
- `ordinary_bound`: single-challenge rectangular bound (`2nb · ε_col + 2mb · ε_row`).
- `event_gap_matrix`, `normalized_matrix_bound`, `adaptive_matrix_bound`:
  tight multi-user, multi-challenge (both batch and fully adaptive interactive
  `IND_{c, u}-CPA`) → multi-instance matrix decision-LWE with ZERO `u`/`c` loss.
- `event_gap_single_secret`, `normalized_single_secret_bound`,
  `frodo_multiuser_uniform_secret`, `adaptive_frodo_uniform_secret`:
  sharp single-secret normal-form and uniform-secret (Theorem 4) decision-LWE
  (`16u · ε_col + 16uc · ε_row`, saving a full factor of `c` on public keys). -/
namespace Theorem3
export PKE.Rectangular (ordinary_bound)
export Theorem3MultiUser (event_gap_matrix normalized_matrix_bound adaptive_matrix_bound
  event_gap_single_secret normalized_single_secret_bound
  frodo_multiuser_uniform_secret_event frodo_multiuser_uniform_secret adaptive_frodo_uniform_secret)
end Theorem3

/-! Normal-form to uniform-secret decision LWE over a power-of-two modulus:
both the printed additive-loss pivot reduction on m+n+k samples and the
four-times-loss Boolean preprocessing circuit on m+n samples. -/
namespace Theorem4
export NormalForm.PivotWork (counted_theorem4)
export NormalForm.BitCircuit (circuit_theorem4)
end Theorem4

/-! Rounded decision LWE and dual discrete-Gaussian sampling to lattice
decoding:
- `certified_closed_decoder`: finite closed-radius opaque-oracle decoder.
- `certified_bit_time_decoder`: unified end-to-end polynomial bit-time Theorem 5
  combining grid square root, scalar Gaussian table compilation, online draws,
  register controller, LWE row bit-circuits, and terminal inner/outer verification.
- `full_radius`: analytical real-lattice theorem. -/
namespace Theorem5
export Lattice.BDDOpaque (certified_closed_decoder)
export Lattice.Theorem5EndToEnd (certified_bit_time_decoder)
export Lattice.BDDFullRadius (full_radius)
end Theorem5

/-! Remark 3 (`[Pei10, Theorem 3.1]`): fixed-width coset DGS simulation up to
`2ε/(1+ε) ≤ 8ε` single-query TV distance and `8 N ε` adaptive `BDDwDGS` oracle
replacement across `N` adaptive queries. The decoder is not instantiated
as such a controller. -/
namespace Remark3
export Lattice.BDDRemark3 (remark3_pointwise_ratio remark3_single_tv remark3_single_8eps
  remark3_adaptive_oracle remark3_adaptive_8eps)
end Remark3

namespace Remark4
open Lattice.BDDOHCP

/-- In the fractional-loss range of Remark 4, one constant C works for every
choice of the scale parameters of the decoding radius. -/
theorem radius_fraction (δ : ℝ) (hδ : 0 < δ) (hlt : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ α q r : ℝ, radius C α q r = (1 - δ) * α * q / r := by
  have pos : 0 < δ * (2 - δ) := mul_pos hδ (by linarith)
  have below_one : δ * (2 - δ) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  let w := Real.sqrt (δ * (2 - δ))
  have w_pos : 0 < w := Real.sqrt_pos.2 pos
  have w_sq : w ^ 2 = δ * (2 - δ) := Real.sq_sqrt pos.le
  have w_lt_one : w < 1 := by nlinarith
  refine ⟨1 / w, (lt_div_iff₀ w_pos).mpr (by linarith), ?_⟩
  intro α q r
  have inv_sq : 1 / (1 / w)^2 = δ * (2 - δ) := by simpa [one_div, inv_pow] using w_sq
  have radicand : 1 - δ * (2 - δ) = (1 - δ)^2 := by ring
  rw [radius, inv_sq, radicand, Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
end Remark4

/-! Section 7.3 games under their explicit hypotheses. SCFR requires distinct
public keys. MAL allows separate pk and sk inputs. The three MAL witnesses use at most
zero, two and zero public oracle queries respectively. The last one,
mal_bind_k_pk_attack, still assumes hdiff.
- Anonymity: `FrodoPKE ANO-CPA` → LWE (`frodoPKE_ano_cpa_*`) and adaptive
  `eFrodoKEM`/`FrodoKEM ANO-CCA` → base PKE `ANO-CPA` + `IND-CPA` (`saltedFO_ano_cca`).
- Robustness: `eFrodoKEM`/`FrodoKEM SCFR-CCA` (`scfr_cca_bound`).
- Positive binding (`[CDM24]`): `MAL-BIND-K-CT`, `LEAK-BIND-K-CT`, `LEAK-BIND-K,PK-CT`,
  `LEAK-BIND-K-PK`, and `LEAK-BIND-K,CT-PK`.
- Negative binding counterexamples (`[CDM24]`): explicit attacks violating
  `HON/LEAK/MAL-BIND-CT-PK`, `HON/LEAK/MAL-BIND-CT-K`, and `MAL-BIND-K-PK`. -/
namespace Section73
export Section73.Anonymity (frodoPKE_ano_cpa_matrix frodoPKE_ano_cpa_single_secret
  frodoPKE_ano_cpa_uniform_secret saltedFO_ano_cca)
export Section73.RobustnessBinding (pkCollisionProb_le_seedCollision ideal_pkCollisionProb_bound
  scfr_cca_bound mal_bind_k_ct leak_bind_k_ct
  leak_bind_k_pk_ct leak_bind_k_pk leak_bind_k_ct_pk
  hon_bind_ct_pk_attack leak_bind_ct_pk_attack mal_bind_ct_pk_attack
  hon_bind_ct_k_attack leak_bind_ct_k_attack mal_bind_ct_k_attack mal_bind_k_pk_attack)
end Section73

/-! Component costs only. The finite sampler, circuit and table models
here do not certify the time of the exported probability reductions. -/
namespace Complexity
export ReductionComplexity (lazy_eq_full_table theorem1_multi_cached_work
  theorem1_lazy_gen_complexity lemma2_reduction_complexity lemma4_tight_reduction_complexity
  simulateMultiUserPKE_spec theorem3_4_multiuser_complexity)
end Complexity

end Frodo.Security.Paper

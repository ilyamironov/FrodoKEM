import SecurityProofs.Figure5.Profile
import SecurityProofs.Correctness.Decoding
import SecurityProofs.Correctness.FailureLaw
import SecurityProofs.Figure5.ExpansionFailure
import SecurityProofs.Figure5.ExpansionLaw
import SecurityProofs.Figure5.WeightCCA
import SecurityProofs.Figure5.WeightVisits
import SecurityProofs.Figure5.ResidualIdeal
import SecurityProofs.Quantum.Rewind
import Selector.FigureIdentity
import Selector.FigureTransfer
import Selector.DuplicateKeys
import Selector.CertProof
import Selector.ClassicalTransfer
import Selector.SeedPrefix
import ReleasePhase
import ReleaseClassical
import ReleaseQuantum
import OnePassJoint
import PublicEnd
import EqualJoint
import StandardDLWE
import Frodo640Theorems
import Classical640
import ClassicalComparison
import ShiftComparison
open Frodo.Security
open Frodo.Security.QuantumPuncture.Rewind
open Frodo.Security.SeedOnly
#print axioms Wire.figure5_to_sim
#print axioms adaptive_seed
#print axioms Branch.compile_score
#print axioms Transport.score
#print axioms Transport.run_eq
#print axioms Exchange.compare_compiled
#print axioms Transport.simulator_rates
#print axioms Wire.measuredAdv_eq_mean
#print axioms Wire.pkeAdv_oracle
#print axioms Wire.badSetup_le
#print axioms Wire.failure_table4
#print axioms Wire.end_to_end
#print axioms Wire.union_bound
#print axioms Wire.table4_640
#print axioms Wire.statistical_640
#print axioms decapsulation_selected
#print axioms Wire.branch_selected
#print axioms Wire.first_hop
#print axioms Wire.avgTrial_price
#print axioms Wire.pick_valid
#print axioms Wire.pick_enc_eq
#print axioms Wire.game_eq
#print axioms Wire.selFail_eq
#print axioms Wire.selFailMessage_eq
#print axioms Wire.selFail_withZero
#print axioms Wire.sel_score_bridge
#print axioms Wire.selCorrection640
#print axioms Wire.pickGap_eq
#print axioms Wire.selFail_dlwe
#print axioms Wire.message_dlwe
#print axioms Wire.selFail_one_bit
#print axioms Wire.selection_end_to_end
#print axioms Wire.cca_selFail
#print axioms Wire.Bits640.guessing_floor
#print axioms Wire.selected_640
#print axioms Wire.selected_dlwe_640
#print axioms Wire.selected_weak_640
#check Wire.selFail_dlwe
#check Wire.cca_selFail
#check Wire.selected_640
#check Wire.selected_dlwe_640
#check Wire.selected_weak_640
#print axioms Figure5Matching.cca_shared_weighted
#print axioms Figure5Matching.cca_ideal640_weighted_tight
#print axioms Figure5Matching.cca_column640_tight
#print axioms Figure5Matching.cca_column640_tight_bits
#print axioms MultiTarget640.classicalCCA
#print axioms MultiTarget640.quantumCCA
#print axioms MultiTarget640.quantumCCA_dlwe
#print axioms MultiTarget640.quantumCCA_restricted
#print axioms MultiTarget640.publicJointSelected
#print axioms Figure5Matching.weighted_nfDLWE
#print axioms Figure5Matching.cca_joint_compact
#print axioms Figure5Matching.cca_joint_compact_cell
#print axioms Figure5Matching.classicalCCA640_nfDLWE
#print axioms Figure5Matching.classicalCCA640_bits
#print axioms Figure5Matching.classicalCCA_nfDLWE
#print axioms Figure5Matching.classicalCCA_statistical
#print axioms Figure5Matching.classicalWorst_one
#print axioms Figure5Matching.weighted_worst
#print axioms Figure5Matching.Comparison.single_bits
#print axioms Figure5Matching.Comparison.statistical_bits
#print axioms Figure5Matching.Comparison.selected_bits
#check Figure5Matching.classicalCCA640_bits
#check MultiTarget640.quantumCCA_dlwe
#check MultiTarget640.classicalCCA
#check MultiTarget640.quantumCCA
#print axioms GHS25.Selector.Shift.Frodo.jointGap_eq_columnGap
#print axioms GHS25.Selector.Shift.Frodo.nfDistinguisher_bounds
#print axioms GHS25.Selector.Shift.Frodo.selected_rate_nfDLWE

-- Fourier-free alternative to Section 5. The large finite checks remain inputs.
#print axioms GHS25.Selector.OneShift.coin_gap
#print axioms GHS25.Selector.OneShift.test_bounds
#print axioms GHS25.Selector.OneShift.selected_rate
#print axioms GHS25.Selector.OneShift.Parameters.bound
#print axioms GHS25.Selector.OneShift.two_tail_eq
#print axioms GHS25.Selector.OneShift.run_le_of_certificate
#print axioms GHS25.Selector.OneShift.exceptional_column_bound
#print axioms GHS25.Selector.OneShift.excess_bound
#print axioms GHS25.Selector.OneShift.markov_excess
#print axioms GHS25.Selector.OneShift.worst_of_second
#print axioms GHS25.Selector.OneShift.table_bound
#print axioms Figure5Matching.weighted_oneShift
#print axioms Figure5Matching.classicalCCA_oneShift
#print axioms Figure5Matching.classicalCCA_oneShift_bits
#print axioms Wire.publicMessage_oneShift
#print axioms Wire.publicMessage_chernoff
#check Wire.publicMessage_chernoff
#print axioms Wire.publicCCA_oneShift
#print axioms Wire.publicMessage_oneShift_bits
#print axioms Wire.publicChooser_oneShift_bits
#print axioms Wire.publicCCA_oneShift_bits
#check GHS25.Selector.OneShift.selected_rate
#check Figure5Matching.classicalCCA_oneShift_bits
#check Wire.publicMessage_oneShift_bits
#check Wire.publicCCA_oneShift_bits

#print axioms SHAKEMatrix.paddedRows_uniform
#print axioms SHAKEMatrix.paddedRows_gen
#print axioms SHAKEMatrix.matrixSetup_mean
#print axioms Wire.publicJointAdv_raw
#print axioms Wire.shakeBase_design
#print axioms Wire.publicAdv_constant
#print axioms Wire.publicSource_eq_mean
#print axioms Wire.publicPick_valid
#print axioms Wire.publicSelFailMessage_eq
#print axioms Wire.publicSelFail_withZero
#print axioms Wire.publicSelFail_enc
#print axioms Wire.publicGame_eq
#print axioms Wire.publicSelFail_eq
#print axioms Wire.publicSelFail_le_worst
#print axioms Wire.publicWorst_le_union
#print axioms Wire.publicWorst_of_fresh
#print axioms Wire.publicCCA
#print axioms Wire.publicCCA_statistical
#print axioms Wire.publicDifference_eq
#print axioms Wire.publicCCA_signedSetup
#print axioms Wire.publicCCA_joint
#print axioms Signed.delta_once_sharp
#print axioms Transport.simulator_once
#print axioms Wire.onePass_signedSetup
#print axioms Wire.onePassProfile
#print axioms Wire.publicJointFail_eq_message
#print axioms Wire.publicCCA_onePass_expanded
#print axioms Wire.publicCCA_onePass_sharp
#print axioms Wire.publicCCA_onePass
#print axioms Wire.publicCCA_onePass32
#check Wire.publicCCA_onePass
#check Wire.publicCCA_onePass32
#print axioms Wire.DirectReads.expansionXor
#print axioms Wire.DirectReads.encryptionOnly
#print axioms Wire.SourceCounted.of_tagged
#print axioms Wire.SourceCounted.zero_iff
#print axioms Wire.SourceCounted.compile
#print axioms Wire.trialSlot_realized
#print axioms Wire.publicPick_coherentAccess
#print axioms Wire.coherent_score_bridge
#print axioms Wire.publicFresh_nfDLWE
#print axioms Wire.publicSelection_nfDLWE
#print axioms Wire.publicMessage_nfDLWE
#print axioms Wire.publicChooser_nfDLWE
#print axioms Wire.publicCCA_nfDLWE
#print axioms Wire.publicCCA_shake
#print axioms Wire.publicChooser640
#print axioms Wire.publicChooser640_union
#print axioms Wire.publicChooser640_small
#print axioms Wire.EqualLimits.amplification_minimum
#print axioms Wire.EqualLimits.max_invocations
#print axioms Wire.EqualLimits.joint640
#print axioms Wire.EqualLimits.jointSingle976
#print axioms Wire.EqualLimits.jointSingle1344
#print axioms Wire.EqualLimits.joint976
#print axioms Wire.EqualLimits.joint1344
#check Wire.publicCCA_statistical
#check Wire.publicMessage_nfDLWE
#check Wire.publicCCA_shake
#check Wire.publicChooser640
#check Wire.publicChooser640_union
#check Wire.EqualLimits.joint640
#check Wire.EqualLimits.joint976
#check Wire.EqualLimits.joint1344

-- Supporting results for the seven-page note.
#print axioms Figure5Profile.keygen_bytes
#print axioms Figure5Profile.encaps_bytes
#print axioms Figure5Profile.decaps_bytes
#print axioms Decoding.bad_residue
#print axioms FailureLaw.profile_failure
#print axioms FailureLaw.symmetric_single
#print axioms Figure5Expansion.table_failure_iff
#print axioms Figure5Expansion.tableFailureMass_lt
#print axioms Figure5Matching.reward_le
#print axioms Figure5Matching.overallSpread_le
#print axioms Figure5Matching.weighted_table
#print axioms Figure5Matching.mean_duplicate_tight
#print axioms Figure5Matching.transfer_visits
#print axioms Figure5Matching.Cert640.delta_le
#print axioms QuantumPuncture.Rewind.common_reference
#print axioms GHS25.Selector.ClassicalAccess.transfer
#print axioms GHS25.Selector.SeedPrefix.transfer

-- Compact bounds and one-pass refinement.
#print axioms Figure5Matching.classical_compact
#print axioms Figure5Matching.classical_compact_of_overhead
#print axioms QuantumPuncture.Rewind.phase_five_thirds
#print axioms QuantumPuncture.Rewind.common_reference_sharp
#print axioms QuantumPuncture.Rewind.Trial.signed_once_sharp
#print axioms QuantumPuncture.Rewind.signed_average_sharp
#print axioms Release.challenges_and_collisions
#print axioms ReleaseCoefficients.coefficients
#print axioms ReleaseCoefficients.single
#print axioms ReleaseQuantum.quantum_compact
#check Figure5Matching.classical_compact_of_overhead
#check ReleaseQuantum.quantum_compact
#check QuantumPuncture.Rewind.signed_average_sharp

import PhysLayoutRead
import PhysGame
import PhysWitnessFinal
import QPublic
import QArithmeticBlocks
import QCursorTape
import QSelectionGate
import QCost
import IndexJoint
import UniformExecution
import UniformExtract
import UniformTranslateDecode
import UniformHistory
import DispatchCost
import DispatchWork
import PrepScript
import MonitorCost
import OracleCost
import LazyGuard
import SharedStream
import SparseCircuit
import SparseExtract
import SparseWidth
import ClassicalGame
import QuantumJoint
import Counts

open Frodo.Security.Figure5Matching.Resources
open Frodo.Security.QuantumPuncture.Rewind
open Frodo.Security.SeedOnly.Wire

#print axioms cca_joint_resources
#print axioms gaussRows_floor
#print axioms profile_resources
#print axioms tape_size
#print axioms time_coefficients
#print axioms space_coefficients
#print axioms sourceSteps_bound
#print axioms Frodo.Security.Figure5Matching.reply_eq_min
#print axioms earlier_spec
#print axioms selectRows_min
#print axioms Instance.respond_min
#print axioms replay_fee
#print axioms observationBudget_bound
#print axioms Meter.coefficients
#print axioms Meter.largest_row
#print axioms Meter.matrix_count
#print axioms Meter.erase_clock
#print axioms Meter.replace_preparation
#print axioms Storage.standard_tapes_bits
#print axioms Storage.tapes_uniform
#print axioms Storage.expansion_bits
#print axioms Storage.dense_register_card
#print axioms records
#print axioms zero_queries
#print axioms priced_eq
#print axioms pricedJointCPA_eq
#print axioms publicCCA_resources

open Frodo.Security

#print axioms Lazy.run_mass
#print axioms Lazy.game_eq
#print axioms Lazy.shared_eq
#print axioms Lazy.run_checked
#print axioms Lazy.local_checked
#print axioms Lazy.program_quota
#print axioms Lazy.guarded_shared
#print axioms Lazy.first_on_clean
#print axioms Lazy.answer_min
#print axioms Lazy.answer_eq
#print axioms Lazy.answer_cost
#print axioms Lazy.profile_answer_cost
#print axioms Lazy.cca_joint_lazy
#print axioms Lazy.cca_joint_guarded

#print axioms Shared.Program.publicKey_eq
#print axioms Shared.Program.encryption_eq
#print axioms Shared.Program.answer_eq
#print axioms Shared.experiment
#print axioms Shared.Monitor.readout
#print axioms Shared.account
#print axioms Shared.joint_eq

#print axioms SeedOnly.SparseDB.read_eq
#print axioms SeedOnly.SparseDB.adjoint
#print axioms SeedOnly.SparseDB.query_exact
#print axioms SeedOnly.SparseDB.extraction_exact
#print axioms SeedOnly.SparseDB.sweep_twice
#print axioms SeedOnly.SparseDB.simulate
#print axioms SeedOnly.SparseDB.prefix_bound
#print axioms SeedOnly.SparseDB.controller_prefix
#print axioms SeedOnly.SparseDB.controller_output
#print axioms SeedOnly.SparseDB.support_embedding
#print axioms SeedOnly.SparseDB.packed_card

#print axioms SeedOnly.PrivateCoins.instrument
#print axioms SeedOnly.PrivateCoins.bit_eval
#print axioms SeedOnly.PrivateCoins.query_count
#print axioms SeedOnly.PrivateCoins.Program.degree
#print axioms SeedOnly.PrivateCoins.Program.same

#print axioms SeedOnly.Wire.uniform_coefficients
#print axioms SeedOnly.Wire.full_eq
#print axioms SeedOnly.Wire.short_eq
#print axioms SeedOnly.Wire.shortJoint_eq
#print axioms SeedOnly.Wire.publicCCA_short
#print axioms SeedOnly.Wire.monitor_cost
#print axioms SeedOnly.Wire.monitor_preservation
#print axioms SeedOnly.Wire.publicCCA_cost

#print axioms Simulation.classical_preservation
#print axioms Simulation.sparse_bound
#print axioms Simulation.quantum_preservation
#print axioms Simulation.both_modes
#print axioms Simulation.packed_width
#print axioms Simulation.packed_preservation
#print axioms Simulation.trace_preservation
#print axioms Simulation.lazy_access
#print axioms Simulation.classical_oracle_preservation

open SeedOnly

#print axioms Assembly.Layout.norm
#print axioms Assembly.checked
#print axioms Assembly.same_find
#print axioms Assembly.circuit_run
#print axioms Assembly.Script.run
#print axioms Assembly.Compatible.correct
#print axioms PrivateCoins.Program.reserve_run
#print axioms PrivateCoins.Program.leaves_eq
#print axioms PrivateCoins.Dispatch.compile_run
#print axioms PrivateCoins.Dispatch.compile_charge
#print axioms PrivateCoins.Dispatch.copy_apply
#print axioms PrivateCoins.Dispatch.copy_twice
#print axioms PrivateCoins.Dispatch.copy_cost
#print axioms PrivateCoins.Dispatch.polynomial
#print axioms PrivateCoins.Dispatch.copy_polynomial
#print axioms PrivateCoins.Dispatch.Schedule.compatible
#print axioms PrivateCoins.Dispatch.Schedule.correct
#print axioms PrivateCoins.Dispatch.Schedule.bounded
#print axioms Prep.prefix_prepared
#print axioms Prep.controller_readout
#print axioms Prep.packed_controller
#print axioms Prep.packed_compatible
#print axioms Prep.script_cost
#print axioms Prep.script_small
#print axioms Prep.wires_bits
#print axioms Prep.wires_preservation
#print axioms Prep.script_bound
#print axioms Assembly.Script.compile_cost
#print axioms Assembly.Script.compile_le
#print axioms Assembly.joint_bits
#print axioms Assembly.Script.bounded
#print axioms Assembly.budget_regular
#print axioms Assembly.script_preservation
#print axioms Assembly.assembled
#print axioms Assembly.compiledCCA

#print axioms Simulation.UniformCircuit.Machine.unique
#print axioms Simulation.UniformCircuit.Uniform.length
#print axioms Simulation.UniformCircuit.Uniform.space_bound
#print axioms Simulation.UniformCircuit.copy_emits
#print axioms UniformGate.sourceInput_injective
#print axioms UniformGate.publicInput_injective
#print axioms UniformGate.inputSize_poly
#print axioms UniformGate.private_answer
#print axioms UniformGate.hash_checked
#print axioms UniformGate.Horner.measured_gates
#print axioms UniformGate.Horner.bit_clean
#print axioms UniformGate.Horner.run_checked
#print axioms UniformGate.expand_apply
#print axioms UniformGate.drawBits_eq
#print axioms UniformGate.binaryTest_eq
#print axioms UniformGate.trial_uniform
#print axioms UniformGate.PortGate.ladder_clean
#print axioms UniformGate.PortGate.transpose_clean
#print axioms UniformGate.PortGate.read_gate
#print axioms UniformGate.PortGate.swap_gate
#print axioms UniformGate.Local.price
#print axioms UniformGate.Local.run_dagger
#print axioms UniformGate.Local.dagger_price
#print axioms UniformGate.write_exact
#print axioms UniformGate.phase_exact
#print axioms UniformGate.hit_exact
#print axioms UniformGate.initial_exact
#print axioms UniformGate.readout_exact
#print axioms UniformGate.ladder_restore
#print axioms UniformGate.elementary
#print axioms UniformGate.Source.ciphertext_roundtrip
#print axioms UniformGate.Source.Family.fit
#print axioms UniformGate.Source.Family.scheduled
#print axioms UniformGate.Source.Family.priced
#print axioms UniformGate.Source.Family.generator_space
#print axioms UniformGate.Source.Family.preservation
#print axioms UniformGate.BasisGate.correct
#print axioms UniformGate.BasisTest.correct
#print axioms UniformGate.BasisParts.correct
#print axioms UniformGate.Refines.parts
#print axioms UniformGate.probeBit_mem
#print axioms UniformGate.parse_small
#print axioms UniformGate.ingest_exact
#print axioms UniformGate.pass_bound
#print axioms UniformGate.Op.dagger_run
#print axioms UniformGate.dagger_run
#print axioms UniformGate.dagger_cost
#print axioms UniformGate.physical_le
#print axioms UniformGate.physical_space
#print axioms UniformGate.physical_bound
#print axioms UniformGate.window_valid
#print axioms UniformGate.window_poly
#print axioms UniformGate.Schedule.generator_live
#print axioms UniformGate.Schedule.parse_charge
#print axioms UniformGate.Schedule.calls
#print axioms UniformGate.Schedule.limits
#print axioms UniformGate.Schedule.both
#print axioms UniformGate.preservation
#print axioms UniformGate.uniformCCA
#print axioms UniformGate.unaryValue_eq
#print axioms UniformGate.generated_sizes
#print axioms UniformGate.Source.Family.fromMachine_eq
#print axioms UniformGate.Schedule.fromMachine_eq
#print axioms UniformGate.binaryJoint_eq
#print axioms UniformGate.binaryLoss_eq
#print axioms UniformGate.window_le
#print axioms UniformGate.counter_checked
#print axioms UniformGate.windowTicks_poly
#print axioms UniformGate.windowSpace_poly
#print axioms UniformGate.runTime_eq
#print axioms UniformGate.generatedSource
#print axioms UniformGate.generatedCCA
#print axioms UniformGate.bounds
#print axioms UniformGate.executed
#print axioms UniformGate.familyCCA
#print axioms UniformGate.Source.state_card
#print axioms UniformGate.Source.step_factor
#print axioms UniformGate.Source.drive_eq
#print axioms UniformGate.StepCircuit.run_xor
#print axioms UniformGate.StepCircuit.run_one
#print axioms UniformGate.StepCircuit.run_twice
#print axioms UniformGate.StepCircuit.reversible
#print axioms UniformGate.StepCircuit.gate_count
#print axioms UniformGate.StepCircuit.wire_count
#print axioms UniformGate.Source.trace_clean
#print axioms UniformGate.Source.one_step
#print axioms UniformGate.Source.path_poly
#print axioms UniformGate.Source.Family.controller_poly
#print axioms UniformGate.RowCheck.measure_clean
#print axioms UniformGate.RowCheck.rows_match
#print axioms UniformGate.RowCheck.circuit_apply
#print axioms UniformGate.RowCheck.space_bound
#print axioms UniformGate.RowCheck.checked
#print axioms UniformGate.RowCheck.poly
#print axioms UniformGate.Source.Translate.compile
#print axioms UniformGate.Source.Translate.probe
#print axioms UniformGate.Source.Translate.decode_ok
#print axioms UniformGate.Source.Translate.decoded
#print axioms UniformGate.RowCheck.no_garbage
#print axioms UniformGate.Source.resume_eq
#print axioms UniformGate.Source.Family.replay
#print axioms UniformGate.RowCheck.compareLive_eq
#print axioms UniformGate.RowCheck.toggle_exact
#print axioms UniformGate.RowCheck.extract_eq
#print axioms UniformGate.RowCheck.first
#print axioms UniformGate.RowCheck.price_le
#print axioms UniformGate.RowCheck.first_poly
#print axioms UniformGate.RowCheck.scan_space
#print axioms UniformGate.RowCheck.scan_poly

-- Indexed classical reduction and primitive costs
#print axioms Indexed.Trie.fetch_eq
#print axioms Indexed.Trie.insert_eq
#print axioms Indexed.Trie.get_put
#print axioms Indexed.Owners.bounds
#print axioms Indexed.Owners.mult_le
#print axioms Indexed.Owners.mult_unique
#print axioms Indexed.split_ok
#print axioms Indexed.split_decode
#print axioms Indexed.split_cost
#print axioms Indexed.user_cost
#print axioms Indexed.digest_cost
#print axioms Indexed.cipher_cost
#print axioms Indexed.addr_cost
#print axioms Indexed.pk_cost
#print axioms Indexed.final_cost
#print axioms Indexed.prefer_eq
#print axioms Indexed.bucket_cost
#print axioms Indexed.indexRow_get
#print axioms Indexed.indexRow_cost
#print axioms Indexed.Good.logged
#print axioms Indexed.Good.issued
#print axioms Indexed.fixed_program
#print axioms Indexed.Plan.Fits.bound
#print axioms Indexed.stream_fits
#print axioms Indexed.single_bucket
#print axioms Indexed.program_fits
#print axioms Indexed.program_quota
#print axioms Indexed.tally_quota
#print axioms Indexed.profile_width
#print axioms Indexed.run_eq
#print axioms Indexed.run_checked
#print axioms Indexed.metered_run
#print axioms Indexed.erase_measure
#print axioms Indexed.Draw.binary_cost
#print axioms Indexed.Draw.sample_mass
#print axioms Indexed.Draw.laws
#print axioms Indexed.Draw.total_bound
#print axioms Indexed.Draw.tally
#print axioms Indexed.Draw.cache_game
#print axioms Indexed.Encryption.checked
#print axioms Indexed.Encryption.refines
#print axioms Indexed.Encryption.metered_bound
#print axioms Indexed.Encryption.metered_eq
#print axioms Indexed.Encryption.quadratic
#print axioms Indexed.Encryption.request_bytes
#print axioms Indexed.Encryption.layout_widths
#print axioms Indexed.Encryption.scalar_width
#print axioms Indexed.target_eq
#print axioms Indexed.program_access_g
#print axioms Indexed.experiment_access
#print axioms Indexed.report_bound
#print axioms Indexed.experiment_bound
#print axioms Indexed.priced_bound
#print axioms Indexed.standard_prices
#print axioms Indexed.time_poly
#print axioms Indexed.space_poly
#print axioms Indexed.polynomial
#print axioms Indexed.measured_eq
#print axioms Indexed.fair_eq
#print axioms Indexed.shared_eq
#print axioms Indexed.cca_joint_indexed

#print axioms UniformGate.Assembler.parse_emit
#print axioms UniformGate.Assembler.emit_le
#print axioms UniformGate.Assembler.emit_poly
#print axioms UniformGate.StepCircuit.physical_basis
#print axioms UniformGate.StepCircuit.physical_twice
#print axioms UniformGate.Source.Adaptive.Compact.mux_ok
#print axioms UniformGate.Source.Adaptive.Compact.next_ok
#print axioms UniformGate.Source.Adaptive.Compact.block_length
#print axioms UniformGate.Source.Adaptive.Compact.basis
#print axioms UniformGate.Source.Adaptive.Compact.uncompute
#print axioms UniformGate.Source.Adaptive.Compact.generated_step
#print axioms UniformGate.Source.Adaptive.Compact.stream_bound
#print axioms UniformGate.Source.Adaptive.execute_eq
#print axioms UniformGate.Source.Adaptive.generated
#print axioms UniformGate.Source.Adaptive.generated_size
#print axioms UniformGate.Source.Adaptive.size_poly
#print axioms UniformGate.Source.Adaptive.test_eq
#print axioms UniformGate.Source.Adaptive.branch_eq
#print axioms UniformGate.Source.Adaptive.compiledCCA
#print axioms UniformGate.Corresponds.gen_iff
#print axioms UniformGate.Corresponds.aes_iff
#print axioms UniformGate.Corresponds.shake_iff
#print axioms UniformGate.Corresponds.win
#print axioms UniformGate.no_common_schedule
#print axioms UniformGate.BySetup.win_eq
#print axioms UniformGate.BySetup.cca
#print axioms UniformGate.Arithmetic.addXor_eq
#print axioms UniformGate.Arithmetic.mulXor_eq
#print axioms UniformGate.Arithmetic.addGates_eq
#print axioms UniformGate.Arithmetic.mulGates_eq
#print axioms UniformGate.Arithmetic.Schedule.adder_basis
#print axioms UniformGate.Arithmetic.Schedule.multiplier_basis
#print axioms UniformGate.Arithmetic.Schedule.adder_length
#print axioms UniformGate.Arithmetic.Schedule.multiplier_length
#print axioms UniformGate.Arithmetic.Blocks.tokens_basis
#print axioms UniformGate.Arithmetic.Blocks.addTokens_basis
#print axioms UniformGate.Arithmetic.Blocks.mulTokens_basis
#print axioms UniformGate.Arithmetic.noiseRun_clean
#print axioms UniformGate.Arithmetic.noiseRun_bound
#print axioms UniformGate.Arithmetic.encodeRun_clean
#print axioms UniformGate.Arithmetic.genXor_eq
#print axioms UniformGate.Arithmetic.genCost
#print axioms UniformGate.Arithmetic.matrix_clean
#print axioms UniformGate.Arithmetic.matrix_cost
#print axioms UniformGate.Arithmetic.matrix_space
#print axioms UniformGate.Arithmetic.matrix_bound
#print axioms UniformGate.Arithmetic.encrypt_clean
#print axioms UniformGate.Arithmetic.restore
#print axioms UniformGate.Arithmetic.checked
#print axioms UniformGate.Arithmetic.profile_limits
#print axioms UniformGate.Arithmetic.comparison_price
#print axioms UniformGate.Arithmetic.compare_clean
#print axioms UniformGate.Arithmetic.compareRow_eq
#print axioms UniformGate.Arithmetic.oracle_apply
#print axioms UniformGate.Arithmetic.calls
#print axioms UniformGate.Arithmetic.no_leak
#print axioms UniformGate.Owner.search_eq
#print axioms UniformGate.Owner.route_eq
#print axioms UniformGate.Owner.linear
#print axioms UniformGate.Arithmetic.QExtract.first
#print axioms UniformGate.Arithmetic.QExtract.first_inv
#print axioms UniformGate.Arithmetic.QExtract.polynomial
#print axioms UniformGate.Arithmetic.QSelected.first
#print axioms UniformGate.Arithmetic.QSelected.space
#print axioms UniformGate.Arithmetic.QSelected.polynomial
#print axioms UniformGate.Arithmetic.QSelected.basis
#print axioms UniformGate.Arithmetic.QSelected.amplitudes
#print axioms UniformGate.Arithmetic.Blocks.addTokens_le
#print axioms UniformGate.Arithmetic.Blocks.mulTokens_le

#print axioms UniformGate.Physical.height_le
#print axioms UniformGate.Physical.family_poly
#print axioms UniformGate.Physical.unpack_label
#print axioms UniformGate.Physical.start_blank
#print axioms UniformGate.Physical.straight_parts
#print axioms UniformGate.Physical.tokens_le
#print axioms UniformGate.Physical.decoded_poly
#print axioms UniformGate.Physical.corresponds
#print axioms UniformGate.Physical.reply_corresponds_of_words
#print axioms UniformGate.Physical.replies_success
#print axioms UniformGate.Physical.Printer.byInput
#print axioms UniformGate.Physical.Printer.byInputBound
#print axioms UniformGate.Physical.machine_corresponds
#print axioms UniformGate.Physical.machine_tokens
#print axioms UniformGate.Physical.read_challenge
#print axioms UniformGate.Physical.machine_decision
#print axioms UniformGate.Physical.machineCCA
#print axioms UniformGate.Corresponds.forward_eq
#print axioms UniformGate.Physical.Example.different
#print axioms UniformGate.Witness.separation
#print axioms UniformGate.Witness.impossible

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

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
#print axioms tieTable_size
#print axioms tieTable_correct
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
#print axioms Lazy.answer_table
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

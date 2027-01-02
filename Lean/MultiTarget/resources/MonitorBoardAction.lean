import MonitorBoardReply
import AddressDetector

/-! Deterministic action of the complete detector, through all four stages.
The input can encode an arbitrary source register. Only the allocated
temporary wires and the two borrowed address buses must start clean. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open Hardware Structural.Control StructPort.Route
open AddressWire.Install (Moves)
open scoped Classical InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] AddressWire.Bridge.exchange
variable {p : Profile} {u c w n k : ℕ}

section
variable {z : Packet p u c} (d : Layout z w n) (h : Tape p) (T : Table p)
    (s : Register p n)

def answered := AddressWire.Bridge.Raw.reply (bus d) h (routed d s)

def checked := Hardware.add d.dst (answered d h s)
    (fun _ => (detector z).eval ((answered d h s).2 ∘ d.src))

theorem check_pull (clean : ∀ i, s.2 (d.tmp i) = false) :
    Fetch.Pull h T (suffixOps d) (answered d h s) (checked d h s) := by
  intro ψ
  have free (i) : (answered d h s).2 ((second d).tmp i) = false := by
    let j := d.tmp (.inr (.inr i))
    change (bus d).update (WidePort.specification h) (routed d s).2 j = false
    rw [WidePort.Bundle.outside (bus d) (WidePort.specification h) _ j
      (fun r => d.away (replyPin r) (.inr (.inr i)))]
    rw [routed,Hardware.add,other]
    · exact clean _
    · intro i hi
      cases d.tmp.injective hi
  rw [suffixOps,block_eq]
  exact (check z w).ok (second d) (answered d h s) free ψ
end

namespace Board
variable (w q k : ℕ) [NeZero u] (z : Packet p u c) (idx : Option ℕ)
    (ops : List (Opcode p)) (fit : ops.length ≤ q) (h : Tape p) (T : Table p)
    (x : Register p (span p w q k))

local notation "lay" => finalLayout w q k z
local notation "prepared₀" => preparedPins w q k z idx ops h T x
local notation "list₀" => wired w q k z idx ops fit
local notation "start₀" => before w u c q k x
local notation "input₀" => (AddressWire.empty p,start₀)

def outcome := checked lay h prepared₀
local notation "result₀" => outcome w q k z idx ops h T x

theorem outcome_header : (result₀).1 = (initial p 0).1 := rfl

theorem read_moves :
    Moves (read w u c q k z idx ops h T fit) start₀ result₀ := by
  have clean := setup_clean w q k z idx ops h T x
  have a : Moves (Assembly.gate h T (block (prepareOps w q k z idx ops fit)))
      start₀ prepared₀ := setup w q k z idx ops h T x fit
  have b : Moves (Assembly.gate h T (block (prefixOps lay)))
      prepared₀ (routed lay prepared₀) := routed_pull lay h T _ clean
  have replyStep := AddressWire.Bridge.Raw.tape_reply (bus lay) h (routed lay prepared₀)
  have d : Moves (Assembly.gate h T (block (suffixOps lay))) (answered lay h prepared₀)
      result₀ := check_pull lay h T _ clean
  exact a.next ((b.next replyStep).next d)

theorem logical_moves :
    Moves (Assembly.gate h T (AddressWire.run list₀)) input₀ (AddressWire.empty p,result₀) := by
  have clean := setup_clean w q k z idx ops h T x
  have a : Moves (Assembly.gate h T (block (prepareOps w q k z idx ops fit)))
      start₀ prepared₀ := setup w q k z idx ops h T x fit
  have b : Moves (Assembly.gate h T (block (prefixOps lay)))
      prepared₀ (routed lay prepared₀) := routed_pull lay h T _ clean
  have replyStep := AddressWire.Bridge.Raw.logical_reply (bus lay) h T (routed lay prepared₀)
    rfl (routed_coded lay _ clean)
  have d : Moves (Assembly.gate h T (block (suffixOps lay))) (answered lay h prepared₀)
      result₀ := check_pull lay h T _ clean
  have old (xs : List (Op p (width p w u c q k + 1))) :=
    AddressWire.legacy_ok xs h T (AddressWire.empty p)
  rw [wired,AddressWire.run_append,AddressWire.run_append,AddressWire.run_append]
  exact (a.along (old _)).next (((b.along (old _)).next replyStep).next (d.along (old _)))

variable {t : ℕ} (coin : Coins p t)

theorem actual_moves :
    Moves ((AddressWire.compile coin list₀).run T) input₀
      (AddressWire.empty p,outcome w q k z idx ops (PrivateCoins.eval coin) T x) := by
  have rel := wired_along w q k z idx ops fit coin T
  rw [fromBits_encode] at rel
  apply Moves.along _ rel
  let V := physical w u c q k z idx ops T fit coin
  let y := outcome w q k z idx ops (PrivateCoins.eval coin) T x
  have eq : V (Loader.vector start₀) = Loader.vector y :=
    (any_initial w u c q k z idx ops T fit coin x).trans
      (read_moves w q k z idx ops fit (PrivateCoins.eval coin) T x).column
  intro ψ
  have he := V.inner_map_map (Loader.vector start₀) ψ
  rw [eq] at he
  simp only [Loader.vector,EuclideanSpace.inner_single_left,map_one,one_mul] at he
  exact he

theorem agree :
    prepared ((AddressWire.compile coin list₀).run T) input₀ =
      prepared (Assembly.gate (PrivateCoins.eval coin) T (AddressWire.run list₀)) input₀ :=
  (actual_moves w q k z idx ops fit T x coin).column.trans
    (logical_moves w q k z idx ops fit (PrivateCoins.eval coin) T x).column.symm

end Board
end
end Frodo.Security.SeedOnly.UniformGate.WideRead

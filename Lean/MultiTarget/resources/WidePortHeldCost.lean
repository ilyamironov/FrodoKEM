import WidePortHeld
import WidePortSparseCost

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Held
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (w q k : ℕ) (le : d ≤ 2*q) (c : Coins p b) (T : Table p)

variable (A : Adapter p w q k)

def moves (q seed field salt : ℕ) :=
  Read.count (cap q) (field+(field+salt)) seed field

theorem middle_cost (p : Profile) (w q k : ℕ) :
    (middle p w q k).length ≤ moves q (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) := by
  have c := Read.code_length p w (addressWidth p) (cap q) (2*q) (spare p w k)
  rw [Read.code,Placement.length_lift,Measured.program,Measured.ops,Placement.length_lift] at c
  change (Placement.lift (sideTwo p w (cap q) (addressWidth p) (2*q) (spare p w k))
    (Route.query p (cap q) (addressWidth p) (Source.Translate.spill p))).length ≤ _
  rw [Placement.length_lift]
  exact c

def localCost {n : ℕ} (gs : List (Local (Header p) n)) :=
  (gs.map (fun g => g.gates (portWidth p))).sum

theorem local_bound {n : ℕ} (gs : List (Local (Header p) n)) :
    localCost gs ≤ gs.length * localRate (portWidth p) := by
  induction gs with
  | nil => simp [localCost]
  | cons g gs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Local.price (portWidth p) g).1 ih

def charge (s : Step p w d) :=
  Full.bill c (commands q (room p w q k) le s.commands) +
    if s.query then 2*localCost A + Full.bill c (middle p w q k) else 0

def sizeBound (seed field salt row addr work clock actions : ℕ) (query : Bool) :=
  actions * actionCost seed field salt row addr work +
    if query then moves clock seed field salt else 0

theorem priced (s : Step p w d) (tariff : ℕ) :
    let seed := 8*p.seedSEBytes
    let field := 8*p.secBytes
    let addr := bits p
    let hw := portBits seed field (rowBits p) addr
    let l := sizeBound seed field (8*p.saltBytes) (rowBits p) addr w q s.commands.length s.query
    let C := plan w q k le c A s
    C.inverse.queries = C.queries ∧ C.queries ≤ l ∧
      charge w q k le c A s + C.queries*tariff ≤
        l*(Full.rate hw addr seed b + tariff) + 2 +
          (if s.query then 2*(A.length * localRate hw) else 0) := by
  intro seed field addr hw l C
  have eq : hw = portWidth p := (port_bits p).symm
  have len := (BitSparse.price q (room p w q k) le s.commands 0).1
  rw [action_cost] at len
  obtain ⟨hc,ht⟩ := Full.priced c (commands q (room p w q k) le s.commands) tariff
  obtain ⟨ac,atw⟩ := Full.priced c (middle p w q k) tariff
  have ml := middle_cost p w q k
  have lc := local_bound A
  have blue := ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (Full.rate (portWidth p) addr seed b + tariff) len) 1)
  have green := atw.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (Full.rate (portWidth p) addr seed b + tariff) ml) 1)
  rw [eq]
  refine ⟨rfl,?_⟩
  unfold C l plan charge sizeBound
  cases s.query
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact ⟨hc.trans len,blue.trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _)⟩
  · simp only [ite_true]
    have calls : (ask w q k c A).queries = (Full.compile c (middle p w q k)).queries := by
      change 0 + ((Full.compile c (middle p w q k)).queries + 0) = _
      simp
    have seq (U V : Shared.Circuit p (Full.Target p (span p w q k))) :
        (Shared.Circuit.seq U V).queries = U.queries + V.queries := rfl
    rw [seq,calls]
    refine ⟨Nat.add_le_add (hc.trans len) (ac.trans ml),?_⟩
    rw [Nat.add_mul,Nat.add_mul]
    dsimp only [seed,field,addr] at *
    omega

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Held

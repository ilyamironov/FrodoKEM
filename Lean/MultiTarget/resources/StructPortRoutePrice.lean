import StructPortRouteLive
import StructExprTape

/-! Physical layout of the exposed cell, including the scratch
for decoding and the separate XOR destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private Cell.Bank.local_price from StructPortPrice
open Simulation Structural.Control
variable {X R : Type} {q a b : ℕ} {p : Profile} (h : Tape p) (T : Table p)

def tokens (p : Profile) (q a b : ℕ) :=
  streamPos (query p q a b) (width_pos _ _ _ _)

theorem parsed_query [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
    (q : ℕ) (tag : X → Figure5QuantumCPA.Addr p) (cx : Address X a) (e : R ≃ Word b)
    (s : State (Register p (wiresUsed q a b)))
    (v : QuantumSparseStorage.SparseKet X R (Visible X p b))
    (agree : ∀ z (r : QuantumSparseStorage.Register X R), r.val.length ≤ q+2 →
      s (live q tag cx e z r) = v (z,r))
    (z : Visible X p b) (r : QuantumSparseStorage.Register X R) (cap : r.val.length ≤ q+1) :
    gate h T (bootPos (tokens p q a b) (width_pos (q+2) a b (extra b))) s (live q tag cx e z r) =
      QuantumSparseStorage.sparseRead (seedPort (h ∘ tag) (paired X p e)) v (z,r) := by
  rw [tokens,parsePos]
  exact query_ok h T q tag cx e s v agree z r cap

theorem query_price (p : Profile) (q a b d : ℕ) :
    blockPhysical d (query p q a b) ≤
      156 * routeBudget (q+2) a b + 2*((34*b+1)*localRate (portWidth p)) + b + 2 +
        blockPhysical d (askHash p (ext (q+2) a b 2)) := by
  have dc := (Cell.Bank.local_price (p:=p) d (Cell.decompress _ (bank (q+2) a b))).trans
    (Nat.mul_le_mul_right _ (Cell.decompress_length _))
  have x : ((Cell.controlledXor (output (q+2) a b) p).map (Op.physical d)).sum = b := by
    simp [Cell.controlledXor,Cell.bitOps,List.map_map,Function.comp_def,Op.physical,Local.gates]
  have m : ((mark p (q+2) a b).map (Op.physical d)).sum = 1 := rfl
  obtain ⟨fw,bw⟩ := path_physical p (q+2) a b (extra b) d
  have lim := (path_budget (Header p) (q+2) a b (extra b) 0).1
  simp only [blockPhysical] at fw bw
  simp only [query,Cell.read,Cell.lookup,updateOps,prekey,blockPhysical,List.map_append,
    List.sum_append,x,m]
  unfold Cell.gates at dc ⊢
  omega

variable (p : Profile) {cap addrBits seedBits d : ℕ → ℕ}

theorem query_space_poly (hq : Poly cap) (ha : Poly addrBits) (hb : Poly seedBits) :
    Poly (fun i => wiresUsed (cap i) (addrBits i) (seedBits i)) :=
  path_wires_poly (hq.add (Poly.const 2)) ha hb (hb.add (hb.add (Poly.const 3)))

theorem query_tokens_poly (hq : Poly cap) (ha : Poly addrBits) (hb : Poly seedBits) :
    Poly (fun i => (tokens p (cap i) (addrBits i) (seedBits i)).length) := by
  refine streamPos_poly (fun i => query p (cap i) (addrBits i) (seedBits i))
    (fun i => width_pos _ _ _ _) (query_space_poly hq ha hb) ?_
  have rt := (Poly.const 156).mul (Simulation.routing (hq.add (Poly.const 2)) ha hb)
  exact (((rt.add ((Poly.const 69).mul hb)).add (Poly.const (BitLinear.gates (p.secBytes*8)))).add
    (Poly.const 6)).of_le fun i => query_length p _ _ _

theorem query_time_poly (hq : Poly cap) (ha : Poly addrBits) (hb : Poly seedBits) (hd : Poly d) :
    Poly (fun i => blockPhysical (d i) (query p (cap i) (addrBits i) (seedBits i))) := by
  have rt := (Poly.const 156).mul (Simulation.routing (hq.add (Poly.const 2)) ha hb)
  have dc := (Poly.const 2).mul ((((Poly.const 34).mul hb).add (Poly.const 1)).mul
    (Poly.const (localRate (portWidth p))))
  have coins := (finite_coins hd (Poly.const (Figure5LimitedEncoding.bits p))).1
  have ph := (Poly.const (BitLinear.gates (p.secBytes*8))).add
    ((Poly.const 2).mul coins)
  refine ((((rt.add dc).add hb).add (Poly.const 2)).add (ph.add (Poly.const 1))).of_le ?_
  intro i
  refine (query_price p _ _ _ _).trans (Nat.add_le_add_left ?_ _)
  rw [hash_physical]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (UniformGate.hash_cost p (d i))) _) _

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route

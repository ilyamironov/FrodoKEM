import WideReadAll
import WidePortShared
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware Structural.Control StructPort.Route MatrixOracle.Demand.Binary

/-- Any octet-aligned string, in the bit order used by the gate
layout, can serve as a digest, message or salt. -/
theorem field_of_bits {l m : ℕ} (x : Bits m) (hlen : m = 8*l) :
    ∃ s : Ietf.Bytes l, List.ofFn x = Figure5Wire.field s := by
  subst m
  exact ⟨WidePort.Switch.group x, by rw [← bytes_bits,WidePort.Switch.bytes_group]⟩

theorem data_coded (v : Pin p w u → Bool) :
    ∃ d m : Field p, ∃ s : Salt p,
      (data p w u).map (Expr.eval v) =
        Figure5Wire.field d ++ Figure5Wire.field m ++ Figure5Wire.field s := by
  obtain ⟨d,hd⟩ := field_of_bits (l:=p.secBytes)
    (fun i => (bankMux i).eval v) (Nat.mul_comm _ _)
  obtain ⟨m,hm⟩ := field_of_bits (fun i => v (msg i)) rfl
  obtain ⟨s,hs⟩ := field_of_bits (l:=p.saltBytes) (fun i => v (saltWire i)) (Nat.mul_comm _ _)
  refine ⟨d,m,s,?_⟩
  simp only [data,List.map_append,List.map_ofFn,Function.comp_def,Expr.eval,hd,hm,hs]

/-- Even an arbitrary selection of user flags yields a valid query.
The active branch packs three byte strings. The inactive branch uses
the designated dummy address. -/
theorem address_coded (v : Pin p w u → Bool) :
    ∃ a, Hardware.eval address v = privateAddr p a := by
  cases hv : v live with
  | false =>
    refine ⟨dummy p,?_⟩
    funext j
    rw [Hardware.eval,address,Packed.mux_eval,Expr.eval,hv]
    rfl
  | true =>
    obtain ⟨d,m,s,eq⟩ := data_coded v
    refine ⟨Shadow.derive d m s,?_⟩
    funext j
    rw [Hardware.eval,address,Packed.mux_eval,Expr.eval,hv,ite_eq_left rfl]
    change _ = Figure5LimitedEncoding.pad (Figure5Wire.field d ++
      Figure5Wire.field m ++ Figure5Wire.field s) j.val
    rw [← eq,Figure5LimitedEncoding.pad]
    split
    next hlt => rw [dite_eq_left (by simpa using hlt),List.getElem_map]
    next hge => simp [hge,Expr.eval]

variable {z : Packet p u c} (d : Layout z w n) (h : Tape p) (T : Table p)
    (s : Register p n)

def routed := Hardware.add (bus d).addr s (Hardware.eval address (s.2 ∘ d.src))

theorem routed_coded (clean : ∀ i, s.2 (d.tmp i) = false) :
    ∃ a, (routed d s).2 ∘ (bus d).addr = privateAddr p a := by
  obtain ⟨a,ha⟩ := address_coded (s.2 ∘ d.src)
  exact ⟨a,(clear_read _ s _ fun j => clean (.inl j)).trans ha⟩

theorem routed_pull (clean : ∀ i, s.2 (d.tmp i) = false) :
    Fetch.Pull h T (prefixOps d) s (routed d s) := by
  intro ψ
  rw [prefixOps,block_eq]
  exact (query p w u).ok (first d) s (fun i => clean (.inr (.inl i))) ψ

open scoped InnerProductSpace

variable {t : ℕ} (coin : Coins p t)

/-- Require only that the physical address bits encode a typed address.
The initial target word can be arbitrary. -/
theorem coded_reply (b : WidePort.Bus p n) (x : Register p n)
    (ok : ∃ a, x.2 ∘ b.addr = privateAddr p a) (ψ : State (Register p n)) :
    WidePort.privateGate b coin ψ x =
    WidePort.tapeGate b (PrivateCoins.eval coin) ψ x := by
  obtain ⟨a,ha⟩ := ok
  rw [WidePort.privateGate,WidePort.tapeGate,WidePort.Bundle.apply_gate,
    WidePort.Bundle.apply_gate,WidePort.Bundle.update,WidePort.Bundle.update,
    ha,WidePort.answer_ok,WidePort.specification,(privateAddr p).injective.extend_apply]
  rfl

theorem coded_column (b : WidePort.Bus p n) (x : Register p n)
    (ok : ∃ a, x.2 ∘ b.addr = privateAddr p a) :
    WidePort.privateGate b coin (Loader.vector x) =
    WidePort.tapeGate b (PrivateCoins.eval coin) (Loader.vector x) := by
  apply ext_inner_right ℂ
  intro ψ
  have aux (f : Bits (A p) → Bits (p.secBytes*8)) :
      inner ℂ (b.gate f p (Loader.vector x)) ψ = b.gate f p ψ x := by
    obtain ⟨v,rfl⟩ := (b.gate f p).surjective ψ
    rw [(b.gate f p).inner_map_map,WidePort.Bundle.apply_gate,WidePort.Bundle.apply_gate,
      WidePort.Bundle.twice]
    simp only [Loader.vector,EuclideanSpace.inner_single_left,map_one,one_mul]
  rw [WidePort.privateGate,WidePort.tapeGate,aux,aux]
  exact coded_reply coin b x ok ψ

theorem routed_reply (clean : ∀ i, s.2 (d.tmp i) = false) (ψ : State (Register p n)) :
    WidePort.privateGate (bus d) coin ψ (routed d s) =
    WidePort.tapeGate (bus d) (PrivateCoins.eval coin) ψ (routed d s) :=
  coded_reply coin _ _ (routed_coded d s clean) ψ

theorem clean_column (clean : ∀ i, s.2 (d.tmp i) = false) :
    prepared (run d h T (WidePort.privateGate (bus d) coin)) s =
    prepared (run d h T (WidePort.tapeGate (bus d) (PrivateCoins.eval coin))) s := by
  let v := prepared (Assembly.gate h T (block (prefixOps d))) s
  have he : v = Loader.vector (routed d s) := (routed_pull d h T s clean).start
  let V := Assembly.gate h T (block (suffixOps d))
  change V (WidePort.privateGate (bus d) coin v) =
    V (WidePort.tapeGate (bus d) (PrivateCoins.eval coin) v)
  rw [he,coded_column coin (bus d) _ (routed_coded d s clean)]

theorem on_supported {I : Type} [Fintype I] (U V : Unitary I) (ψ : State I)
    (agree : ∀ i, ψ i ≠ 0 → prepared U i = prepared V i) : U ψ = V ψ := by
  have expand : ψ = ∑ i, ψ i • Loader.vector i := by
    ext i
    have at_i := inner_sum (𝕜:=ℂ) Finset.univ (fun j => ψ j • Loader.vector j)
      (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.inner_single_left,map_one,one_mul] at at_i
    rw [at_i]
    simp [Loader.vector]
  rw [expand,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul,map_smul]
  by_cases hz : ψ i = 0
  · simp [hz]
  exact congrArg (fun v => ψ i • v) (agree i hz)

/-- No hypothesis on source pins, initial reply bits or inactive lanes.
Only the temporary wires of this stage must be clean on support. -/
theorem clean_run (ψ : State (Register p n))
    (clean : ∀ x, ψ x ≠ 0 → ∀ i, x.2 (d.tmp i) = false) :
    run d h T (WidePort.privateGate (bus d) coin) ψ =
    run d h T (WidePort.tapeGate (bus d) (PrivateCoins.eval coin)) ψ :=
  on_supported _ _ ψ fun x hx => clean_column d h T x coin (clean x hx)

end
end Frodo.Security.SeedOnly.UniformGate.WideRead

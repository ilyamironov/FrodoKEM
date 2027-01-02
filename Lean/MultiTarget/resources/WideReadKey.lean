import WideReadDetect
import WidePort

/-! Synthesize the work-bus address. The digest is multiplexed by user,
the message comes from the selected record, and the salt from the actual
submission. All inactive cases issue one fixed, well-formed dummy call. -/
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

open private StructPort.Measured.bit_at from RouteReadBits
open MatrixOracle.Demand.Binary

theorem salt_bits (s : Salt p) : List.ofFn (saltBit s) = Figure5Wire.field s := by
  apply List.ext_getElem (by simp [Nat.mul_comm])
  intro j hj hk
  rw [List.getElem_ofFn]
  have e (t : Fin (p.saltBytes * 8)) :
      (Figure5Wire.field s)[t.val]? = some (saltBit s t) := by
    obtain ⟨⟨m,n⟩,rfl⟩ := (finProdFinEquiv (m:=p.saltBytes) (n:=8)).surjective t
    change (Figure5Wire.bits (Ietf.octets s))[n.val + 8*m.val]? = _
    rw [StructPort.Measured.bit_at _ _ (by simp [Ietf.octets])]
    simp only [saltBit,Equiv.symm_apply_apply]
    rfl
  have hu := e ⟨j,by simpa using hj⟩
  simp only [List.getElem?_eq_getElem hk,Option.some.injEq] at hu
  exact hu.symm

theorem field_bits (s : Field p) : List.ofFn (privateCode p s) = Figure5Wire.field s := by
  apply List.ext_getElem (by simp [Nat.mul_comm])
  intro j hj hk
  rw [List.getElem_ofFn,StructPort.Measured.private_bits]
  simp only [List.getElem?_eq_getElem hk,Option.getD_some]

def bankMux (j : Fin (PackedDetector.F p)) : Gate p w u :=
  disj (fun i => both (.var (user i)) (.var (dg i j))) (List.finRange u)

def data (p : Profile) (w u : ℕ) : List (Gate p w u) :=
  List.ofFn bankMux ++ List.ofFn (fun i => .var (msg i)) ++ List.ofFn (fun i => .var (saltWire i))

def address (j : Fin (A p)) : Gate p w u :=
  let v := data p w u
  let d := if hj : j.val < v.length then v[j.val] else .bit (decide (j.val = v.length))
  Packed.Mux (.var live) d (.bit (privateAddr p (dummy p) j))

variable (z : Packet p u c) (h : Tape p) (T : Table p)
    (x : Packed.Decision p w u) (a : Bits (PackedDetector.F p)) (l r : Bool) (b : Bits (w+1))
    (i : Fin u) (ct : Cipher p) (y : Derive p)

local notation "X" => pins z h T (Packed.Decision.request i ct (some y)) a l r b

theorem mux_ok (j : Fin (PackedDetector.F p)) :
    (bankMux j).eval X = privateCode p (digest z h i) j := by
  have hu (m : Fin u) : X (user m) = decide (m = i) := rfl
  apply Bool.eq_iff_iff.mpr
  simp [bankMux,disj_eval,both,Expr.eval,hu,dg_ok]

theorem data_ok :
    (data p w u).map (Expr.eval X) = Figure5Wire.field (digest z h i) ++
      Figure5Wire.field y.2.1 ++ Figure5Wire.field ct.2 := by
  have sm (j : Fin (p.saltBytes*8)) : X (saltWire j) = saltBit ct.2 j := rfl
  unfold data
  simp only [List.map_append,List.map_ofFn,Function.comp_def,Expr.eval,
    mux_ok,msg_ok,sm]
  rw [field_bits,bytes_bits,salt_bits]

theorem address_ok (j : Fin (A p)) :
    (address j).eval (pins z h T x a l r b) = privateAddr p (key z h x) j := by
  rw [address,Packed.mux_eval,Expr.eval]
  rcases x with _|v|_|⟨i,ct,_|y⟩
  all_goals try rfl
  rw [live_ok]
  simp only [Option.isSome_some,ite_true,key]
  change _ = Figure5LimitedEncoding.pad (Figure5Wire.field (digest z h i) ++
    Figure5Wire.field y.2.1 ++ Figure5Wire.field ct.2) j.val
  rw [← data_ok z h T a l r b i ct y,Figure5LimitedEncoding.pad]
  split
  next hlt => rw [dite_eq_left (by simpa using hlt),List.getElem_map]
  next hge => simp [hge,Expr.eval]

theorem address_size (j : Fin (A p)) :
    (address j (w:=w) (u:=u)).size ≤ u*2+1 := by
  have bound (g : Gate p w u) (hg : g ∈ data p w u) : g.size ≤ u*2 := by
    simp only [data,List.mem_append,List.mem_ofFn] at hg
    rcases hg with (⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩
    · unfold bankMux
      simpa using disj_size (I:=Pin p w u) (d:=1)
        (fun m => both (.var (user m)) (.var (dg m i))) (List.finRange u)
        (by intro m; exact le_rfl)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  simp only [address,Packed.Mux,Expr.size]
  split
  · have := bound _ (List.getElem_mem ‹_›)
    omega
  · simp [Expr.size]

end
end Frodo.Security.SeedOnly.UniformGate.WideRead

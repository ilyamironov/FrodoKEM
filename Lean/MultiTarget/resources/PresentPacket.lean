import RoutePacket
import FreeDetect

/-! Print an address translation from a single public-key row. Only the key
payload needs packet reads. The delimiter, padding and clear address depend
solely on the profile. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet serial)
open Frodo.KEM (Profile)
open private key_eq from ReaderPublic
open private pk_len from SecurityProofs.Quantum.Figure5.QuantumXOF
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 7500

variable {p : Profile} {u c d : ℕ}

def delta (z : Packet p u c) (v : Fin u) : Bits (Figure5LimitedEncoding.bits p) :=
  fun k => privateAddr p (.inl (z.1.keys v)) k ^^ privateAddr p (FreeDetect.clear p).1 k

theorem packet_key (z : Packet p u c) (v : Fin u) (k : Fin (Figure5LimitedEncoding.bits p))
    (h : k.val < 8*p.pkBytes) :
    (serial true z)[v.val*(8*p.pkBytes)+k.val]? = some (privateAddr p (.inl (z.1.keys v)) k) := by
  have eq := congrFun (key_eq z v) ⟨k.val,h⟩
  change (serial true z)[v.val*(8*p.pkBytes)+k.val]? =
    (serialized p (.inl (z.1.keys v)))[0+k.val]? at eq
  have lt : k.val < (serialized p (.inl (z.1.keys v))).length := by rw [pk_len]; exact h
  change _ = some (Figure5LimitedEncoding.pad (serialized p (.inl (z.1.keys v))) k.val)
  erw [eq,Nat.zero_add,List.getElem?_eq_getElem lt,Figure5LimitedEncoding.pad,dite_eq_left lt]

theorem key_pad (z : Packet p u c) (v : Fin u) (k : Fin (Figure5LimitedEncoding.bits p))
    (h : ¬k.val < 8*p.pkBytes) :
    privateAddr p (.inl (z.1.keys v)) k = decide (k.val = 8*p.pkBytes) := by
  have hn : ¬k.val < (serialized p (.inl (z.1.keys v))).length := by rw [pk_len]; exact h
  change Figure5LimitedEncoding.pad (serialized p (.inl (z.1.keys v))) k.val = _
  rw [Figure5LimitedEncoding.pad,dite_eq_right hn,pk_len]

variable {U C : ℕ → ℕ} {i : ∀ j, Packet p (U j) (C j) → List ℕ → Fin (U j)}

def deltaReader (idx : Counter (packetInput p U C true) d (fun j z r => (i j z r).val))
    (k : Fin (Figure5LimitedEncoding.bits p)) :
    Read (packetInput p U C true) d (fun j z r => delta z (i j z r) k) := by
  let b := privateAddr p (FreeDetect.clear p).1 k
  by_cases h : k.val < 8*p.pkBytes
  · let pos := (idx.mul (Counter.const (8*p.pkBytes))).add (Counter.const k.val)
    exact ((packetAt true pos).map (fun w => w.getD false ^^ b)).congr (by
      intro j z r _
      rw [packet_key z (i j z r) k h]
      rfl)
  · exact (Read.const (decide (k.val = 8*p.pkBytes) ^^ b)).congr (by
      intro j z r _
      rw [delta, key_pad z (i j z r) k h])

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present

import StructObserveAtom

/-! # Sparse outer-record implementation of a measured observation

The database budget only counts the lower sparse label. The gate action
is correct on dirty labels and every supported superposition. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open StepCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 95000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c : ℕ}
namespace Observation
namespace Record
open Physical.HeaderGate Rewind
variable {a n k d : ℕ}
namespace Sparse
open QuantumSparseStorage.SlotGates
variable {q H : ℕ} [LinearOrder (Derive p)]

variable (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q H : ℕ) (m₀ : Field p) (z : Physical.Entry p w)
    (r : Cursors p w u)

def stream (m : Scratch (Physical.entryWidth p w) (k+1)) (a q H : ℕ) :
    Routed.Ops p ((Physical.entryWidth p w + width p w a q H) + k) :=
  (atoms m (entry z z) (entry z ∘ result p w) (wire r a q H)).map (emit p)

theorem parsed (m : Scratch (Physical.entryWidth p w) (k+1)) (a q H : ℕ) :
    (parse ((Physical.entryWidth p w + width p w a q H) + k)
      (tape z r m a q H)).boot = block (stream z r m a q H) :=
  parse_code (entry z z) (entry z ∘ result p w) (wire r a q H) p m

def live (p : Profile) [LinearOrder (Derive p)] (w d q : ℕ)
    (x : Physical.Entry p w × Physical.Label p w d) :=
  Physical.cost p w d x.2 ≤ q

theorem atom (cap : d ≤ H) (m : Scratch (Physical.entryWidth p w) (k+1))
    (b : Word (k+1)) (free : clean m b) :
    Routed.Atom (w:=((Physical.entryWidth p w + width p w a q H) + k)) (layout (k:=k+1) cx q H m₀ z cap b) t T (live p w d q) (live p w d q)
      (Control.record z (observe r) d) (stream z r m a q H) := by
  exact record_atom (a:=Physical.entryWidth p w) (n:=width p w a q H) (k:=k) t T (wire r a q H) (entry z) (Physical.label (h:=d) cx q H 0 m₀ z)
    (fun v => v.2.1.2.2.2 r.target) (wire_read cx q H m₀ z r) z (result p w) m b free
    (layout (k:=k+1) cx q H m₀ z cap b) rfl (fun x => Physical.cost p w d x ≤ q)

private theorem parsed_run {I : Type} [Fintype I] {wt : I → ℕ} {B : ℕ}
    (L : Assembly.Layout wt B (Register p (n+1))) (P : I → Prop) (U : Unitary I)
    (l : Routed.Ops p n) (xs : List (Token p)) (h : (parse n xs).boot = block l)
    (ok : Routed.Atom L t T P P U l) (v : State I) (hv : Routed.On P v) :
    Assembly.gate t T (parse n xs).boot (L.pack v) = L.pack (U v) ∧ Routed.On P (U v) := by
  rewrite [h]
  exact Routed.Atom.apply L t T ok v hv

set_option linter.defProp false in
def pack_parsed (cap : d ≤ H) (m : Scratch (Physical.entryWidth p w) (k+1))
    (b : Word (k+1)) (free : clean m b)
    (v : State (Physical.Entry p w × Physical.Label p w d)) (hv : Routed.On (live p w d q) v) :=
  parsed_run (n:=((Physical.entryWidth p w + width p w a q H) + k)) t T
    (layout (k:=k+1) cx q H m₀ z cap b) (live p w d q) (Control.record z (observe r) d)
    (stream z r m a q H) (tape z r m a q H) (parsed z r m a q H)
    (atom t T cx q H m₀ z r cap m b free) v hv

theorem length_le (m : Scratch (Physical.entryWidth p w) (k+1)) (a q H : ℕ) :
    (stream z r m a q H).length ≤ 34*Physical.entryWidth p w + 32 := by
  rw [stream,List.length_map]
  exact atom_bound m (entry z z) (entry z ∘ result p w) (wire r a q H)

theorem physical_le (m : Scratch (Physical.entryWidth p w) (k+1)) (a q H tariff : ℕ) :
    blockPhysical tariff (stream z r m a q H) ≤ 34*Physical.entryWidth p w + 33 :=
  price m (entry z z) (entry z ∘ result p w) (wire r a q H) p tariff

end Sparse
end Record
end Observation
end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive

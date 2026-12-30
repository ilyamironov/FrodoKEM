import Preservation
import SharedGame

/-! Gate and storage budgets for a fixed family of public controllers.
The sparse bound is for one pass. An implemented monitor and its actual
inverse have the same register layout on all states. -/
namespace Frodo.Security.Simulation
open SeedOnly QuantumPuncture.Rewind

/-- All bounds are uniform in the transcripts. Counts are per pass.
`unit` also bounds the time and width for a public word, a local
instruction, an address, a payload write, and a single row predicate.
Table-dependent operations must use an explicit lookup. -/
structure Budget where
  users : ℕ
  cap : ℕ
  probes : ℕ
  shared : ℕ
  hashes : ℕ
  localOps : ℕ
  workspace : ℕ
  address : ℕ
  seed : ℕ
  field : ℕ
  unit : ℕ
  access : ℕ
  frontTime : ℕ
  frontSpace : ℕ

namespace Budget
variable (b : Budget)

def entries := 2*b.probes
def length (L : ℕ) := (2*L-1)*b.hashes
def live := b.users + 6*(b.users*b.cap)
def localPrice (L : ℕ) :=
  b.unit + PrivateCoins.queryWork (b.length L) b.field +
    SparseDB.readWork b.entries b.address b.seed b.unit b.unit +
    SparseDB.extractWork b.entries b.address b.unit

def setup (L : ℕ) :=
  b.frontTime + b.live*b.unit + PrivateCoins.seedBits (b.length L) b.field

def time (L : ℕ) :=
  b.setup L + Shared.work L b.shared b.localOps b.access (b.localPrice L)

def scratch (L : ℕ) :=
  SparseDB.space b.entries b.address b.seed b.unit +
    PrivateCoins.queryWork (b.length L) b.field + 2*b.field

def space (L : ℕ) :=
  b.frontSpace + b.live*b.unit + PrivateCoins.seedBits (b.length L) b.field +
    Shared.space b.workspace (b.scratch L)

end Budget

/-- Primitive assumptions are uniform in the public inputs. The count
of local instructions includes controlled branches and routing. -/
structure Regular (b : ℕ → Budget) : Prop where
  users : Poly fun n => (b n).users
  cap : Poly fun n => (b n).cap
  probes : Poly fun n => (b n).probes
  shared : Poly fun n => (b n).shared
  hashes : Poly fun n => (b n).hashes
  localOps : Poly fun n => (b n).localOps
  workspace : Poly fun n => (b n).workspace
  address : Poly fun n => (b n).address
  seed : Poly fun n => (b n).seed
  field : Poly fun n => (b n).field
  unit : Poly fun n => (b n).unit
  access : Poly fun n => (b n).access
  frontTime : Poly fun n => (b n).frontTime
  frontSpace : Poly fun n => (b n).frontSpace

theorem quantum_preservation {b : ℕ → Budget} {L : ℕ → ℕ} (h : Regular b) (hl : Poly L) :
    Poly (fun n => (b n).time (L n)) ∧ Poly (fun n => (b n).space (L n)) := by
  have two := Poly.const 2
  have q := ((two.mul hl).sub (g:=fun _ => 1)).mul h.hashes
  have live := (h.users.add ((Poly.const 6).mul (h.users.mul h.cap))).mul h.unit
  obtain ⟨hash,key⟩ := finite_coins q h.field
  obtain ⟨read,scan,db⟩ := sparse_bound (two.mul h.probes) h.address h.seed
    h.unit h.unit h.unit h.unit
  have fee := ((h.unit.add hash).add read).add scan
  have aux := (db.add hash).add (two.mul h.field)
  obtain ⟨t,s⟩ := shared_bound hl h.shared h.localOps h.access fee h.workspace aux
  exact ⟨(((h.frontTime.add live).add key).add t), (((h.frontSpace.add live).add key).add s)⟩

theorem both_modes {b : ℕ → Budget} {L : ℕ → ℕ} (h : Regular b)
    (minimal : ∀ n, L n ≤ 1 ∨ (L n - 1)^2 < 2*(b n).probes) :
    (Poly (fun n => (b n).time 1) ∧ Poly (fun n => (b n).space 1)) ∧
    (Poly (fun n => (b n).time (L n)) ∧ Poly (fun n => (b n).space (L n))) :=
  ⟨quantum_preservation h (Poly.const 1), quantum_preservation h (h.probes.window minimal)⟩

end Frodo.Security.Simulation

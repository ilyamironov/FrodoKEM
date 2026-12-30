import Shared
import LazyFlow

/-!
# Shared expansion calls in a classical interaction

A source can interleave row lookups with ordinary oracle operations.
The public matching scan only needs one encryption row per log entry.
-/
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5Expansion Figure5Matching Games
open Frodo.KEM (Profile)
open OracleComp OracleSpec
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 5000

variable {p : Profile} {ι α : Type} {spec : OracleSpec.{0,0} ι}

/-- In every branch, the ordinary request and its argument are fixed
before seeing another expansion row. Both tags draw on one budget. -/
inductive Reads : ℕ → ℕ → (Table p → OracleComp spec α) → Prop
  | pure {b q} (a : α) : Reads b q (fun _ => pure a)
  | failure {b q} : Reads b q (fun _ => failure)
  | step {b q} (i : ι) (x : spec.domain i)
      (k : spec.range i → Table p → OracleComp spec α)
      (next : ∀ y, Reads b q (k y)) :
      Reads b (q+1) (fun T => OracleComp.lift (query (spec := spec) i x) >>= fun y => k y T)
  | lookup {b q} (x : Address p) (k : Answer p → Table p → OracleComp spec α)
      (next : ∀ v, Reads b q (k v)) :
      Reads (b+1) q (fun T => k (read T x) T)

namespace Reads
variable {A : Table p → OracleComp spec α} {b q : ℕ}

/-- The raw, padded table used by the existing tagged budget can simulate
the new source without giving it either unused buffer. -/
theorem raw (h : Reads b q A) :
    GHS.XBudget (fun _ => 1) b q (fun t : RawTable p => A (unpack p t)) := by
  induction h with
  | pure x => exact .pure x
  | failure => exact .failure
  | step i x k _ ih =>
    exact .step i x (fun y t => k y (unpack p t)) (by omega) (fun y => ih y)
  | lookup x k _ ih =>
    simp_rw [read_unpack]
    exact .lookup x (fun v t => k (project x v) (unpack p t)) (fun v => ih (project x v))

theorem ordinary (h : Reads b q A) (T : Table p) :
    USimulation.Within (fun _ => 1) (A T) q := by
  simpa only [unpack_pad] using h.raw.within (pad T)

theorem independent (h : Reads 0 q A) (T U : Table p) : A T = A U := by
  generalize e : 0 = b at h
  induction h with
  | pure | failure => rfl
  | step i x k _ ih => simp only [fun y => ih y e]
  | lookup => cases e

end Reads

namespace Program
open Figure5Matching.Resources
variable (base : Ietf.Primitives) (pk : Pub p)
    (parse : Field p → Salt p → Bits → Option (Field p)) (dg : Field p)
    (ct : Body p × Salt p)

local notation "Log" => Lazy.Log (Seed p)

/-- One tagged read per entry, even on a failed parse. Each step
compares at most one address with the retained minimum. -/
def scan : Log → Option Bits → Program p (Option Bits)
  | [], best => .done best
  | (x,r)::xs, best => .ask (.inr r) fun v => .step
      (scan xs (updateBest (fun m => Figure5Public.addr (wire p) m ct.2 dg) best
        (Lazy.matchOne parse (fun m seed => encryptBuffer p base pk m seed (buffer v))
          dg ct (x,r))))

theorem scan_bound (xs : Log) (best : Option Bits) :
    Within (scan base pk parse dg ct xs best) xs.length xs.length := by
  induction xs generalizing best with
  | nil => exact .done _
  | cons h xs ih =>
    rcases h with ⟨x,r⟩
    apply Within.ask
    intro v
    exact .step (ih _)

theorem scan_eq (T : Table p) (xs : Log) (best : Option Bits) :
    run T (scan base pk parse dg ct xs best) =
      xs.foldl (fun acc y => updateBest (fun m => Figure5Public.addr (wire p) m ct.2 dg) acc
        (Lazy.matchOne parse ((pke p (primitives p base T)).encrypt pk) dg ct y)) best := by
  induction xs generalizing best with
  | nil => rfl
  | cons h xs ih =>
    rcases h with ⟨x,r⟩
    have enc (m : Field p) :
        encryptBuffer p base pk m r (buffer (read T (.inr r))) =
          (pke p (primitives p base T)).encrypt pk m r := encryption_eq base pk m r T
    rw [scan,run,run,ih,List.foldl_cons]
    simp only [Lazy.matchOne,enc]

def answer (xs : Log) : Program p (Option Bits) :=
  bind (fun best => .step (.done best)) (scan base pk parse dg ct xs none)

theorem answer_bound (xs : Log) :
    Within (answer base pk parse dg ct xs) xs.length (xs.length + 1) :=
  bind_bound (r:=0) (s:=1) (scan_bound _ _ _ _ _ _ _) (fun _ => .step (.done _))

theorem answer_eq (T : Table p) (xs : Log) :
    run T (answer base pk parse dg ct xs) =
      Lazy.answer (wire p) parse ((pke p (primitives p base T)).encrypt pk) dg ct xs := by
  rw [answer, run_bind, scan_eq]
  rfl

end Program
end
end Frodo.Security.Shared

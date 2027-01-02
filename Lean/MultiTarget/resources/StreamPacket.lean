import StreamBit
import StreamOpcode

/-! Script-indexed access to the public input and optional matrix bank.
A missing bit returns none, so a zero bit is distinguishable from the end
of the packet. The same reader works with either cache convention. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}


open Frodo.Security.SeedOnly.UniformGate
open Frodo.KEM (Profile)
open MatrixOracle (Packet serial encodeCache)
variable {p : Profile} {u c : ℕ → ℕ} {d : ℕ}
    {val : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}

def packetAt (readCache : Bool) (index : Counter (packetInput p u c readCache) d val) :
    Read (packetInput p u c readCache) d (fun n z ctx => (serial readCache z)[val n z ctx]?) :=
  Read.bit index

theorem packetAt_ok (readCache : Bool)
    (index : Counter (packetInput p u c readCache) d val)
    (n : ℕ) (z : Packet p (u n) (c n)) (ctx : List ℕ) (r : Box.Bits) (R : ℕ)
    (h : ctx.length = d) (le : (store ctx r).length ≤ R) :
    let g := packetAt readCache index
    let i := Routine.home n (serial readCache z)
    let w := Box.home [] (store ctx r)
    (g.program (α:=α)).OK i w (serial readCache z)[val n z ctx]? i w [] (g.time n R) :=
  (packetAt readCache index).correct n z ctx r R h le

theorem packetAt_public (readCache : Bool)
    (index : Counter (packetInput p u c readCache) d val)
    (n : ℕ) (z : Packet p (u n) (c n)) (ctx : List ℕ) (r : Box.Bits) (R : ℕ)
    (h : ctx.length = d) (le : (store ctx r).length ≤ R)
    (inBounds : val n z ctx < inputSize p (u n) (c n)) :
    let g := packetAt readCache index
    let i := Routine.home n (serial readCache z)
    let w := Box.home [] (store ctx r)
    (g.program (α:=α)).OK i w (publicInput z.1)[val n z ctx]? i w [] (g.time n R) := by
  have eq : (serial readCache z)[val n z ctx]? = (publicInput z.1)[val n z ctx]? := by
    cases readCache
    · rfl
    · exact List.getElem?_append_left (by rw [publicInput_exact];exact inBounds)
  rw [← eq]
  exact packetAt_ok _ _ _ _ _ _ _ h le

theorem packetAt_cache
    (index : Counter (packetInput p u c true) d val)
    (n : ℕ) (z : Packet p (u n) (c n)) (ctx : List ℕ) (r : Box.Bits) (R : ℕ)
    (h : ctx.length = d) (le : (store ctx r).length ≤ R)
    (j : Fin (u n*(p.n*(p.n*p.d)))) (offset : val n z ctx = inputSize p (u n) (c n)+j.val) :
    let g := packetAt true index
    let i := Routine.home n (serial true z)
    let w := Box.home [] (store ctx r)
    (g.program (α:=α)).OK i w (some (encodeCache p (u n) z.2 j)) i w [] (g.time n R) := by
  have eq : (serial true z)[val n z ctx]? = some (encodeCache p (u n) z.2 j) := by
    simp only [serial,ite_true,offset]
    rw [List.getElem?_append_right (by rw [publicInput_exact];omega),
      publicInput_exact,Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn]
  rw [← eq]
  exact packetAt_ok _ _ _ _ _ _ _ h le

theorem packetAt_past (readCache : Bool)
    (index : Counter (packetInput p u c readCache) d val)
    (n : ℕ) (z : Packet p (u n) (c n)) (ctx : List ℕ) (r : Box.Bits) (R : ℕ)
    (h : ctx.length = d) (le : (store ctx r).length ≤ R)
    (past : inputSize p (u n) (c n)+(if readCache then u n*(p.n*(p.n*p.d)) else 0) ≤ val n z ctx) :
    let g := packetAt readCache index
    let i := Routine.home n (serial readCache z)
    let w := Box.home [] (store ctx r)
    (g.program (α:=α)).OK i w none i w [] (g.time n R) := by
  have eq : (serial readCache z)[val n z ctx]? = none :=
    List.getElem?_eq_none (by rw [MatrixOracle.serial_exact];exact past)
  rw [← eq]
  exact packetAt_ok _ _ _ _ _ _ _ h le

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming

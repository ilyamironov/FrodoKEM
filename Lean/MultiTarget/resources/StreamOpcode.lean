import StreamSource
import StreamAccess
import StreamRouted

/-! Source opcode selection on the actual serialized matrix packet.
Each branch may print a script using the same enclosing probe and tick
registers. Out-of-range accesses return none. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Gen
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {α γ δ S : Type}


open Frodo.Security.SeedOnly.UniformGate
open Frodo.KEM (Profile)
open MatrixOracle (Packet serial)
variable {p : Profile} {u c w : ℕ → ℕ} {d : ℕ}

abbrev packetInput (p : Profile) (u c : ℕ → ℕ) (readCache : Bool) :=
  fun n => @serial p (u n) (c n) readCache

def sourceAt (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool)
    {val : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}
    (index : Counter (packetInput p u c readCache) d val) :
    Read (packetInput p u c readCache) d (fun n z ctx => (a.code n z.1.keys)[val n z ctx]?) :=
  Read.ofPrefix (X:=fun n => Packet p (u n) (c n))
    (input:=packetInput p u c readCache) (u:=u)
    (γ:=Source.Opcode p) (out:=a.code) (src:=fun _ => sourceInput)
    sizes.users (8*p.pkBytes) a.uniform (fun _ z => z.1.keys)
    (fun n z => (sourceInput_exact (p:=p) (u:=u n) z.1.keys).trans (Nat.mul_comm (u n) (8*p.pkBytes)))
    (fun _ z => serial_prefix readCache z) index

def atTick (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool)
    (j : Fin d)
    {body : Option (Source.Opcode p) → ∀ n, Packet p (u n) (c n) → List ℕ → List α}
    (pgr : ∀ b, Script (packetInput p u c readCache) d (body b)) :
    Script (packetInput p u c readCache) d (fun n z ctx =>
      body (a.code n z.1.keys)[atReg j.val ctx]? n z ctx) :=
  (sourceAt a sizes readCache (Counter.reg j)).branch pgr

theorem sourceAt_ok (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool)
    {val : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}
    (index : Counter (packetInput p u c readCache) d val)
    (n : ℕ) (z : Packet p (u n) (c n)) (ctx : List ℕ) (r : Box.Bits) (R : ℕ)
    (h : ctx.length = d) (le : (store ctx r).length ≤ R) :
    let g := sourceAt a sizes readCache index
    let i := Routine.home n (serial readCache z)
    let w := Box.home [] (store ctx r)
    (g.program (α:=α)).OK i w (a.code n z.1.keys)[val n z ctx]? i w [] (g.time n R) :=
  (sourceAt a sizes readCache index).correct n z ctx r R h le

theorem sourceUniform_ok (a : Source.Family p u w) (sizes : Sizes u c) (readCache : Bool)
    (n : ℕ) (z : Packet p (u n) (c n)) :
    let g := sourceUniform a sizes readCache
    g.machine.emits n (serial readCache z) (g.time n) (a.code n z.1.keys) :=
  (sourceUniform a sizes readCache).generates n z

end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming

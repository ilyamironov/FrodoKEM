import AddressWireOps

/-! The schedule uses one signal wire for the terminal event and every
probe. Each instruction addresses the same physical register. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)

structure Probe (p : Profile) (w : ℕ) where
  before : List (Instr p (w+1))
  test : List (Instr p (w+1))
  oracle : List (Instr p (w+1))

structure Listing (p : Profile) (w : ℕ) where
  boot : List (Instr p (w+1))
  probes : List (Probe p w)
  tail : List (Instr p (w+1))
  signal : Fin (w+1)

end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary

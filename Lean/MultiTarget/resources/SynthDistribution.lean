import SharedGame
namespace Frodo.Security.Shared
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion Figure5MeasuredMulti
open QuantumPuncture Rewind SeedOnly.Wire SHAKEMatrix
open Frodo.KEM (Profile)
open GHS25.Selector.Shift (Law)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 120000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 5000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c n : ℕ} [NeZero u] [NeZero c]
  {I W : Type} [Fintype I] [Fintype W] [LinearOrder (Derive p)]
local notation "J" => GHS5.Slot u c

variable (base : Ietf.Primitives) (A : Table p → Parallel.Strategy p W n u)
    (D Q d : ℕ) (fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d)
open private from_plan from SharedGame
theorem same_distribution (b : Monitor p I) (T : Table p) (v : J → Rich p)
    (s : J → Salt p) (w : Coins p u c) (body : J → Body p) (m : J → Field p)
    (mode : Public.Mode)
    (ok : Hybrid.win (b.output T .once) = Hybrid.win (publicTest base A c D Q d fit v s w body m .once)) :
    b.output T mode = publicTest base A c D Q d fit v s w body m mode := by
  exact @from_plan p I _ _ J (Field p)
    ((J → Field p) × (J → Seed p) × Bool) (Salt p) (Coins p u c) (Body p)
    (denseEnum (Field p) (Field p) (Salt p) (Seed p) (Parallel.Work p W n) (planHeight A c v))
    _ Prod.fst (Q+d) (planAt base A c D Q d fit v)
    b T s w body m mode (publicTest base A c D Q d fit v) (test_planAt base A c D Q d fit v) ok
end
end Frodo.Security.Shared

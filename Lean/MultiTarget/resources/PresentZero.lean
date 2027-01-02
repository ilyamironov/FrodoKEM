import RoutePlace

/-! The first temporary is set to true. Each succeeding one records
    whether every address bit seen so far is zero. After toggling the
    flag, execute the same rungs in reverse to release the workspace. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def rung (p : Profile) {n m : ℕ} (addr : Fin m → Fin (n+1))
    (tmp : Fin (m+1) → Fin (n+1)) (k : Fin m) : List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.x (addr k))),
   .legacy (.localGate (.ccx (addr k) (tmp k.castSucc) (tmp k.succ))),
   .legacy (.localGate (.x (addr k)))]

def zeroCode (p : Profile) {n m : ℕ} (addr : Fin m → Fin (n+1))
    (tmp : Fin (m+1) → Fin (n+1)) (flag : Fin (n+1)) : List (AddressWire.Instr p (n+1)) :=
  [.legacy (.localGate (.x (tmp 0)))] ++
  (List.finRange m).flatMap (rung p addr tmp) ++
  [.legacy (.localGate (.cx (tmp (Fin.last m)) flag))] ++
  (List.finRange m).reverse.flatMap (rung p addr tmp) ++
  [.legacy (.localGate (.x (tmp 0)))]

structure Good {n m : ℕ} (addr : Fin m → Fin (n+1))
    (tmp : Fin (m+1) → Fin (n+1)) (flag : Fin (n+1)) : Prop where
  inj : Function.Injective tmp
  above : ∀ k r, tmp r ≠ addr k
  off : ∀ k, flag ≠ addr k
  far : ∀ r, flag ≠ tmp r

variable (p : Profile) {n m : ℕ}

theorem zero_length (addr : Fin m → Fin (n+1)) (tmp : Fin (m+1) → Fin (n+1))
    (flag : Fin (n+1)) : (zeroCode p addr tmp flag).length = 6*m+3 := by
  have len (l : List (Fin m)) : (l.flatMap (rung p addr tmp)).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 3+3*l.length = _
      omega
  simp only [zeroCode,List.length_append,List.length_cons,List.length_nil,len,
    List.length_reverse,List.length_finRange]
  omega

theorem zero_elementary {addr : Fin m → Fin (n+1)} {tmp : Fin (m+1) → Fin (n+1)}
    {flag : Fin (n+1)} (ok : Good addr tmp flag) :
    ∀ g ∈ zeroCode p addr tmp flag, MarkGate.Elementary g := by
  have hr (k : Fin m) : ∀ g ∈ rung p addr tmp k, MarkGate.Elementary g := by
    intro g hg
    simp only [rung,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · trivial
    · exact ⟨(ok.above _ _).symm,ok.inj.ne (show k.castSucc ≠ k.succ from fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Fin.val e)),(ok.above _ _).symm⟩
    · trivial
  intro g hg
  simp only [zeroCode,List.mem_append,List.mem_singleton,List.mem_flatMap] at hg
  rcases hg with (((rfl|⟨k,_,hk⟩)|rfl)|⟨k,_,hk⟩)|rfl
  · trivial
  · exact hr k g hk
  · exact (ok.far _).symm
  · exact hr k g hk
  · trivial

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present

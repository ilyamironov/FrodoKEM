import IndexCosts
import IndexExact
import IndexDrawRun
import IndexMeasure
import IndexWidth
import IndexEncryption

/-! Instantiate the indexed reduction on the IETF representations. The
statement compares the two CPA games directly. In particular, the extra
digest reads do not enlarge the weighted premise of the CCA theorem. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {W : Type} [Fintype W] [Nonempty W]

def experiment (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  program (keys p u) (wire p) (pke p (model p (matrixFamily p (base x.1)) x.2))
    (Vector.replicate p.secBytes 0 : Field p) pub cap (A x)

def test (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  run (experiment p u cap base A x pub).tree .empty

omit [Fintype W] [Nonempty W] in
theorem measured_eq (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :
    (fun z => z.log.value) <$> measure (experiment p u cap base A x pub) .empty =
      test p u cap base A x pub :=
  erase_measure _ _

theorem shared_eq (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :
    let E := fun x : W × Setup p => pke p (model p (matrixFamily p (base x.1)) x.2)
    sharedCPA (jointSetup W p) E u cap (test p u cap base A) =
      sharedCPA (jointSetup W p) E u cap (Lazy.test p u cap base A) := by
  intro E
  unfold sharedCPA NoiseMixture.mixture
  apply congrArg (PMF.bind (jointSetup W p))
  funext x
  exact game_eq (E x) u cap (fun pub => (experiment p u cap base A x pub).tree)
    (Lazy.experiment p u cap base A x)
    (fun pub => fixed_program (keys p u) (wire p) (parseRow p) (split_ok p u) (parseRow_ok p)
      (E x) (Vector.replicate p.secBytes 0) pub cap (A x))

theorem fair_eq (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :
    let E := fun x : W × Setup p => pke p (model p (matrixFamily p (base x.1)) x.2)
    sharedCPA (jointSetup W p) E u cap
      (fun x pub => Draw.cacheRun (Draw.cell p) (experiment p u cap base A x pub).tree .empty) =
      sharedCPA (jointSetup W p) E u cap (test p u cap base A) := by
  intro E
  unfold sharedCPA NoiseMixture.mixture
  apply congrArg (PMF.bind (jointSetup W p))
  funext x
  exact Draw.cache_game (E x) u cap (Draw.cell p) (fun pub => (experiment p u cap base A x pub).tree)

/-- Each indexed target can use the counted encryption service with the
same public generator and expansion oracle as key generation. -/
theorem target_eq (p : Profile) (base : Primitives) (x : Setup p)
    (pk : Pub p) (m : Field p) (r : Seed p) :
    let service := Encryption.metered (matrixFamily p base x.1) pk m r
    Shared.Program.run x.2 service =
      (pke p (model p (matrixFamily p base) x)).encrypt pk m r ∧
    Shared.Program.charge x.2 1 0 service = 1 ∧
    Shared.Program.charge x.2 1 1 service = encTime p :=
  Encryption.metered_eq _ _ _ _ _

end
end Frodo.Security.Figure5Matching.Resources.Indexed

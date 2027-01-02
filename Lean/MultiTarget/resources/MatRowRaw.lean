import MatRowCore
import MatRowPort
import SecurityProofs.Figure5.FreshMatrixOracle

/-! The public seed uses sixteen bytes in the profile code. Reindexing
the existing ideal SHAKE setup preserves the full function law, including
the correlations induced by repeated seeds. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo SeededEncryption
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def reindex (p : Profile) : Figure5FreshMatrixOracle.Table p ≃ Oracle p :=
  (bytesEquiv 16).arrowCongr (Equiv.refl _)

theorem reindex_apply (p : Profile) (G : Figure5FreshMatrixOracle.Table p)
    (s : SHAKEMatrix.Seed) :
    reindex p G (bytesEquiv 16 s) = G s := by
  change G ((bytesEquiv 16).symm (bytesEquiv 16 s)) = _
  rw [Equiv.symm_apply_apply]

theorem raw (p : Profile) (t : SHAKEMatrix.RawOracle p) :
    ofBase p (SHAKEMatrix.oracle p t) = reindex p (SHAKEMatrix.expanded p t) := by
  funext s
  obtain ⟨a,rfl⟩ := (bytesEquiv 16).surjective s
  rw [reindex_apply]
  rfl

theorem raw_row (p : Profile) (method : p.generator = .shake) (t : SHAKEMatrix.RawOracle p)
    (s : SHAKEMatrix.Seed) (i : Fin p.n) :
    answer (d:=p.d) (n:=p.n) (ofBase p (SHAKEMatrix.oracle p t)) (bytesEquiv 16 s,i) =
      rowCode p.d p.n (SHAKEMatrix.row p (t s i)) := by
  rw [raw]
  unfold answer
  dsimp only
  rw [reindex_apply]
  exact congrArg _ (funext (SHAKEMatrix.gen_entries p method t s i))

local instance : Fintype (Ietf.Bytes 16) := Fintype.ofEquiv _ (bytesEquiv _)

theorem shake_law (p : Profile) (method : p.generator = .shake) :
    (SHAKEMatrix.flat (SHAKEMatrix.RawOracle p)).map
      (fun t => ofBase p (SHAKEMatrix.oracle p t)) =
        SHAKEMatrix.flat (Oracle p) := by
  have h := congrArg (PMF.map (reindex p)) (SHAKEMatrix.oracle_law p method)
  rw [PMF.map_comp] at h
  exact (congrArg (fun f => (SHAKEMatrix.flat (SHAKEMatrix.RawOracle p)).map f)
    (funext (raw p))).trans (h.trans (SHAKEMatrix.flat_equiv (reindex p)))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle

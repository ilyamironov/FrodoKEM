import MatRowRaw
import SecurityProofs.Classical.Figure5.FreshGenSource

/-! The public matrix port uses exactly the decoded seed-indexed setup
sampled by the existing Figure 5 experiments. SHAKE uses independent
rows. AES uses a permutation for each key. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo SeededEncryption Figure5FreshGenSource
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 7000

def distribution (p : Profile) : PMF (Oracle p) :=
  (law p).map (reindex p)

theorem family_table (p : Profile) (base : Ietf.Primitives)
    (G : Figure5FreshMatrixOracle.Table p) :
    ofBase p (family p base G) = reindex p G := by
  funext s
  obtain ⟨a,rfl⟩ := (bytesEquiv 16).surjective s
  rw [reindex_apply]
  exact gen_eq p base G a

theorem family_law (p : Profile) (base : Ietf.Primitives) :
    (law p).map (fun G => ofBase p (family p base G)) = distribution p := by
  simp only [family_table,distribution]

theorem raw_shake (p : Profile) (method : p.generator = .shake) (base : Ietf.Primitives)
    (t : SHAKEMatrix.RawOracle p) :
    ofBase p (Figure5FreshGenPrimitives.rawBase p base t) = reindex p (SHAKEMatrix.expanded p t) := by
  funext s
  obtain ⟨a,rfl⟩ := (bytesEquiv 16).surjective s
  rw [reindex_apply]
  exact Figure5FreshGenPrimitives.raw_gen p method base t a

theorem raw_shake_law (p : Profile) (method : p.generator = .shake) (base : Ietf.Primitives) :
    (SHAKEMatrix.flat (SHAKEMatrix.RawOracle p)).map
      (fun t => ofBase p (Figure5FreshGenPrimitives.rawBase p base t)) = distribution p := by
  have h := congrArg (PMF.map (reindex p)) (SHAKEMatrix.oracle_law p method)
  rw [PMF.map_comp] at h
  simp only [distribution,law,method,ite_true,raw_shake p method]
  exact h

theorem raw_aes (p : Profile) (method : p.generator = .aes) (base : Ietf.Primitives)
    (σ : Figure5FreshAESOracle.Cipher) :
    ofBase p (Figure5FreshGenAES.rawBase base σ) =
      reindex p (Figure5FreshAESOracle.decoded p σ) := by
  funext s
  obtain ⟨a,rfl⟩ := (bytesEquiv 16).surjective s
  rw [reindex_apply]
  exact Figure5FreshGenAES.raw_gen p method base σ a

theorem raw_aes_law (p : Profile) (method : p.generator = .aes) (base : Ietf.Primitives) :
    (SHAKEMatrix.flat Figure5FreshAESOracle.Cipher).map
      (fun σ => ofBase p (Figure5FreshGenAES.rawBase base σ)) = distribution p := by
  simp only [distribution,law,method,reduceCtorEq,ite_false,raw_aes p method,
    Figure5FreshAESOracle.tableLaw, PMF.map_comp]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle

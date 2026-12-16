import SecurityProofs.Figure5.MatchingTree
import SecurityProofs.Figure5.DecapGuessROM

/-! Separate the finite prekey table from the other Figure 5 randomness.
The off-support completion is also independent of the prekeys. -/
namespace Frodo.Security.Figure5Matching
open Games
noncomputable section

variable {D R K SS : Type}

def extend (b : Finset Bits) (outside : Bits → K) (k : b → K) (x : Bits) : K :=
  if h : x ∈ b then k ⟨x,h⟩ else outside x

variable [Nonempty D] [Nonempty R] [Nonempty K] [Nonempty SS]

/-- Fix a placeholder prekey on the covered rows so the remaining components
can be used before the random prekey table has been sampled. -/
def fixedRows (b : Finset Bits) (d : b → D) (r : b → R) (f : b → SS) : Tables D R K SS :=
  Figure5DecapGuessROM.assemble b d r (fun _ => Classical.choice (inferInstance : Nonempty K)) f

open private Figure5DecapGuessROM.asTables Figure5DecapGuessROM.cover Figure5DecapGuessROM.join
  from SecurityProofs.Figure5.DecapGuessROM in
theorem assemble_eq (b : Finset Bits) (d : b → D) (r : b → R) (k : b → K) (f : b → SS) :
    Figure5DecapGuessROM.assemble b d r k f =
      let T := fixedRows (K := K) b d r f
      Tables.mk T.G₁ (fun x => ((T.G₂ x).1, extend b (fun y => (T.G₂ y).2) k x)) T.F := by
  let T := fixedRows (K := K) b d r f
  apply congrArg (fun x : Bits → R × K => Tables.mk T.G₁ x T.F)
  change (Figure5DecapGuessROM.assemble b d r k f).G₂ =
    fun x => ((T.G₂ x).1, extend b (fun y => (T.G₂ y).2) k x)
  funext x
  by_cases hx : x ∈ b <;>
    simp [extend, T, fixedRows, Figure5DecapGuessROM.assemble, Figure5DecapGuessROM.asTables,
      ROMExt.complete, Figure5DecapGuessROM.cover, Figure5DecapGuessROM.join, hx]
  rfl

end
end Frodo.Security.Figure5Matching

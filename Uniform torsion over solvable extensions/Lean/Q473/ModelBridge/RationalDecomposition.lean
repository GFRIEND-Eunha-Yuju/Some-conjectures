import Q473.ModelBridge.SimpleData
import Q473.ModelBridge.PowerBaseChange

/-! The rational isogeny decomposition supplies the simultaneous split
action. The passage to split coefficients is independent of the absence
of CM factors. -/

open Q473.Variety
namespace Q473.ModelBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
  {N σ : Type} [Fintype N] {M : σ → Matrix N N ℤ}

theorem RationalDecomposition.split (h : RationalDecomposition A M) :
    SplitHomology A M := by
  classical
  obtain ⟨B, finB, X, m, E, P, hsplit, hE⟩ := h
  letI : Fintype B := finB
  intro L _ _ _
  exact power_split_of_rational (A := A) (M := M) L
    (fun b => Fin (X b).d) (fun b => (X b).V) (fun b => (X b).D)
    (fun b => (X b).B.dim) (fun b => (X b).t) (fun b => (X b).s)
    (fun b => (X b).d) m (fun b => (X b).witness)
    E P hE (fun b => Module.finBasis (X b).D (X b).V)
    (fun b => Classical.choice (hsplit b L))

theorem RationalDecomposition.regular (h : RationalDecomposition A M)
    (hcm : NoGeometricCMFactor A) : RegularGenerators M :=
  h.split.regular hcm

end Q473.ModelBridge

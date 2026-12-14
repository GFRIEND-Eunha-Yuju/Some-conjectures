import Q473.Variety.HomologyAction
import Q473.Variety.Character
import Q473.Variety.CharacterMatrix
import Q473.Variety.ComplexAction

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.Variety
open Q473.ModelBridge

variable {K : Type} [Field K] {A : AbelianVariety K}

/-- Analytic input expressed entirely on the complex torus. The endomorphisms
are natural transformations on schemes over the geometric point. -/
def ContinuousTorusAction (A : AbelianVariety K) : Prop :=
  ∃ (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)),
    ∀ F : GeometricEndFamily A, Continuous (fun z => e (F.complex ι (e.symm z)))

theorem ContinuousTorusAction.integral (h : ContinuousTorusAction A) :
    HasIntegralTorusAction A := by
  obtain ⟨ι, e, hc⟩ := h
  refine ⟨ι, e, ?_⟩
  intro f
  obtain ⟨F, hF⟩ := f.property
  let φ := e.toAddMonoidHom.comp ((F.complex ι).comp e.symm.toAddMonoidHom)
  obtain ⟨M, hm⟩ := continuous_torus_matrix circle_character φ (hc F)
  refine ⟨M, ?_⟩
  intro x a
  have eq : φ (e (A.toComplex ι x)) = e (A.toComplex ι (f.val x)) := by
    change e (F.complex ι (e.symm (e (A.toComplex ι x)))) = _
    rw [e.symm_apply_apply, F.complex_toComplex, hF]
  exact (congrFun eq.symm a).trans (hm (e (A.toComplex ι x)) a)

end Q473.Variety

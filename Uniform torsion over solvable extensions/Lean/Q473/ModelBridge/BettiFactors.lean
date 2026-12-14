import Q473.ModelBridge.IsogenyFactors

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
    {N : Type} [Fintype N] [DecidableEq N]

/-- Compare the action on each individual variety before taking composites. -/
structure BettiComparisonData
    (P : PullbackModel A (geometricSpec K).hom)
    (s : IsogenyFactors A P.variety)
    (H : RationalHomology (AlgebraicClosure K))
    (M : ↥(geometricEndRing A) → Matrix N N ℤ) where
  ambient : H.H P.variety ≃ₗ[ℚ] (N → ℚ)
  factors : ∀ b, H.H (s.X b).B ≃ₗ[ℚ] (s.X b).V
  ambient_map : ∀ a : ↥(geometricEndRing A), ∀ f : GeometricEndFamily A,
    f.app (geometricSpec K) (𝟙 _) = a.val → ∀ x,
    ambient (H.map (liftGeometric P f) x) =
      Matrix.toLin' ((M a).map (fun z => (z : ℚ))) (ambient x)
  factor_map : ∀ b (h : GroundMap (s.X b).B (s.X b).B) (r : (s.X b).O),
    h.app (CMBasePoint _) = (s.X b).act r → ∀ x,
    factors b (H.map h x) = (s.X b).ι r • (factors b x)

theorem poincare_of_isogenies
    (P : PullbackModel A (geometricSpec K).hom)
    (s : IsogenyFactors A P.variety)
    (H : RationalHomology (AlgebraicClosure K))
    {M : ↥(geometricEndRing A) → Matrix N N ℤ}
    (t : BettiComparisonData P s H M) : PoincareData A M := by
  let f := (s.forward H t.factors).comp t.ambient.symm.toLinearMap
  let j := t.ambient.toLinearMap.comp (s.backward H t.factors)
  refine ⟨s.I, s.finite, s.dec, s.X, s.count, f, j, s.n, s.pos, ?_, ?_, s.splits, ?_⟩
  · intro x
    change t.ambient (s.backward H t.factors
      (s.forward H t.factors (t.ambient.symm x))) = _
    rw [s.backward_forward, map_smul, LinearEquiv.apply_symm_apply]
  · intro x
    change s.forward H t.factors (t.ambient.symm
      (t.ambient (s.backward H t.factors x))) = _
    rw [LinearEquiv.symm_apply_apply, s.forward_backward]
  · intro a
    obtain ⟨u, hu⟩ := a.property
    let r := liftGeometric P u
    let T := f.comp ((Matrix.toLin' ((M a).map (fun z => (z : ℚ)))).comp j)
    have entry (b c : s.I) (i : Fin (s.count b)) (l : Fin (s.count c)) (v : (s.X c).V) :
        T (Pi.single c (Pi.single l v)) b i =
          t.factors b (H.map ((s.proj b i).comp (r.comp (s.inc c l)))
            ((t.factors c).symm v)) := by
      change t.factors b (H.map (s.proj b i) (t.ambient.symm
        (Matrix.toLin' ((M a).map (fun z => (z : ℚ)))
          (t.ambient (s.backward H t.factors (Pi.single c (Pi.single l v))))))) = _
      rw [s.backward_single, ← t.ambient_map a u hu, LinearEquiv.symm_apply_apply, H.comp, H.comp]
    constructor
    · intro b c hbc i l v
      rw [entry, s.distinct b c hbc ((s.proj b i).comp (r.comp (s.inc c l))), H.zero, map_zero]
    · intro b i l
      obtain ⟨w, hw⟩ := s.allEnds b ((s.proj b i).comp (r.comp (s.inc b l)))
      refine ⟨w, fun v => ?_⟩
      rw [entry, t.factor_map b _ w hw, LinearEquiv.apply_symm_apply]

end Q473.ModelBridge

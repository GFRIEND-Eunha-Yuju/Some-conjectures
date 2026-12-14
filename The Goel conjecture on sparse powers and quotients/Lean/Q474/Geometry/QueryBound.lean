import Q474.Geometry.QueryCheck
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

set_option maxHeartbeats 2300000 in
theorem queryTest_bound (C : QueryCertificate) (sound : QuerySound C) (test : QuerySemi C) :
    Can (ALL (ι k : Type) [Fintype ι] [Field k] [NumberField k] [ERep ι] [ERep k],
      finData ι ⟶ₑ enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code) (g : ι → k) (s : List (MvPolynomial (Bool × Option ι) k)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m)),
      ESCH k U V, INPUT (p : V ⟶ U) (t : Shape)
      (f : U ⟶ target t (base (Sp k))) (J : V.X.IdealSheafData) (i : Fin t.n),
      ALL (_ : AlgebraicGeometry.IsIntegral U.X) (_ : AlgebraicGeometry.IsIntegral V.X)
        (_ : Smooth V.π) (_ : IsProjective V.π) (hf : IsClosedImmersion f.hom)
        (_ : (J.support : Set V.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set U.X)ᶜ)
        (_ : queryTest C a rel s U V p t f hf J i),
      FIND v : MvPolynomial (Bool × Option ι) k × ℕ,
        torusPresentation k (Option ι) v.1 ∉ nodeRadical (torusPresentation k (Option ι)) s ∧
        ∀ m, nodeHit (torusPresentation k (Option ι))
          (fun n => torusEvaluation (orbitTuple g hg n)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation k (Option ι) v.1) ≠ 0 →
          m ≤ v.2) := by
  eff_intro' ι k a rel g s hgen ha hr hg hind U V p t f J i hu hv hs hproj hf he h
  unfold queryTest at h
  eff_obtain z hz := can_search _ _ h
  · eff_apply projection_queries k t.n <;> eff
  · eff_intro z
    eff_apply (semi_queryHit C sound test) ι k a rel s hgen ha hr U V p t f J i hu hv hs hproj hf he z <;> eff
  have hvz := sound k a rel hgen ha hr U V p t f hf J i he z hz.1
  eff_have : getE (shapeEmbedding f hf).n
  · eff_change getE t.n
    eff
  eff_apply effective_query_open ι k U V (shapeEmbedding f hf) p J he a rel g s i z
    hgen ha hr hg hind hvz hz.2 <;> eff

end
end Q474.Geometry


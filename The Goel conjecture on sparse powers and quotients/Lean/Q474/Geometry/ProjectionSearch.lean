import Q474.Geometry.ProjectionCode

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {α K : Type} [Fintype α] [Field K] [NumberField K]

theorem projection_cover (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (s : List (MvPolynomial (Bool × Option α) K))
    (hn : nodeRadical (torusPresentation K (Option α)) s ≠ ⊥)
    (hp : (nodeRadical (torusPresentation K (Option α)) s).IsPrime)
    (R : ProjectionTest K)
    (complete : ∀ X Y p t f hf J k,
      displayData g s X Y p (embeddingOpen (shapeEmbedding f hf)) (shapeEmbedding f hf) J k →
      R X Y p t f hf J k) :
    (∃ d b, timeTest s d b) ∨
    ∃ (X Y : SchFT K) (p : Y ⟶ X) (z : ProjectionCode X Y), projectionPass R X Y p z := by
  rcases prime_display g hg hind s hn hp with h | ⟨X,Y,p,T,t,f,hf,J,k,hd⟩
  · exact Or.inl h
  have he : T = embeddingOpen (shapeEmbedding f hf) := by
    ext x
    exact (hd.2.2.2.2.2.2.2.1 x).trans (embeddingOpen_iff _ x).symm
  subst T
  exact Or.inr ⟨X,Y,p,⟨t,f,J,k⟩,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hf,
    hd.2.2.2.2.2.1,complete X Y p t f hf J k hd⟩

set_option maxHeartbeats 4000000 in
theorem projection_search :
    Can (ALL (ι k : Type) [Fintype ι] [Field k] [NumberField k] [ERep ι] [ERep k],
      finData ι ⟶ₑ enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code) (g : ι → k)
        (s : List (MvPolynomial (Bool × Option ι) k)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : ι → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ b i) ^ m))
        (_ : nodeRadical (torusPresentation k (Option ι)) s ≠ ⊥)
        (_ : (nodeRadical (torusPresentation k (Option ι)) s).IsPrime)
        (R : ProjectionTest k) (_ : ∀ X Y p t f hf J i,
          displayData g s X Y p (embeddingOpen (shapeEmbedding f hf)) (shapeEmbedding f hf) J i →
          R X Y p t f hf J i),
      (ESCH k U V, INPUT (p : V ⟶ U) (t : Shape) (f : U ⟶ target t (base (Sp k)))
        (J : V.X.IdealSheafData) (i : Fin t.n),
        ALL (_ : AlgebraicGeometry.IsIntegral U.X) (_ : AlgebraicGeometry.IsIntegral V.X)
          (_ : Smooth V.π) (_ : IsProjective V.π) (hf : IsClosedImmersion f.hom)
          (_ : (J.support : Set V.X) = p.hom ⁻¹'
            (embeddingOpen (shapeEmbedding f hf) : Set U.X)ᶜ),
          semi (R U V p t f hf J i)) ⟶ₑ
      (ESCH k U V, INPUT (p : V ⟶ U) (t : Shape) (f : U ⟶ target t (base (Sp k)))
        (J : V.X.IdealSheafData) (i : Fin t.n),
        ALL (_ : AlgebraicGeometry.IsIntegral U.X) (_ : AlgebraicGeometry.IsIntegral V.X)
          (_ : Smooth V.π) (_ : IsProjective V.π) (hf : IsClosedImmersion f.hom)
          (_ : (J.support : Set V.X) = p.hom ⁻¹'
            (embeddingOpen (shapeEmbedding f hf) : Set U.X)ᶜ)
          (_ : R U V p t f hf J i),
        FIND v : MvPolynomial (Bool × Option ι) k × ℕ,
          torusPresentation k (Option ι) v.1 ∉ nodeRadical (torusPresentation k (Option ι)) s ∧
          ∀ m, nodeHit (torusPresentation k (Option ι))
            (fun n => torusEvaluation (orbitTuple g hg n)) s m →
            torusEvaluation (orbitTuple g hg m) (torusPresentation k (Option ι) v.1) ≠ 0 →
            m ≤ v.2) ⟶ₑ
      FIND v : MvPolynomial (Bool × Option ι) k × ℕ,
        torusPresentation k (Option ι) v.1 ∉ nodeRadical (torusPresentation k (Option ι)) s ∧
        ∀ m, nodeHit (torusPresentation k (Option ι))
          (fun n => torusEvaluation (orbitTuple g hg n)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation k (Option ι) v.1) ≠ 0 →
          m ≤ v.2) := by
  eff_intro' ι k a rel g s hgen ha hr hg hind hn hp R complete +test +bound
  let P := fun (U V : SchFT k) (p : V ⟶ U) => ∃ z, projectionPass R U V p z
  eff_have check : ESCH k U V, INPUT (p : V ⟶ U) (z : ProjectionCode U V),
      semi (projectionPass R U V p z)
  · eff_intro' U V p z
    eff_apply semi_projectionPass k a rel hgen ha hr R U V p z
    all_goals eff
  eff_apply prime_search ι k g s hg P (projection_cover g hg hind s hn hp R complete)
  · eff
  · eff
  · eff
  · eff
  · eff_intro' U V p
    unfold P
    eff_apply can_semi_exists
    · eff_apply projection_codes k U V <;> eff
    eff_intro z
    eff_apply check U V p z <;> eff
  · eff_intro' U V p h
    eff_obtain z hz := can_search _ _ h
    · eff_apply projection_codes k U V <;> eff
    · eff_intro z
      eff_apply check U V p z <;> eff
    obtain ⟨hu,hv,hs,hproj,hf,he,hR⟩ := hz
    eff_apply bound U V p z.1 z.2.1 z.2.2.1 z.2.2.2 hu hv hs hproj hf he hR <;> eff

end
end Q474.Geometry



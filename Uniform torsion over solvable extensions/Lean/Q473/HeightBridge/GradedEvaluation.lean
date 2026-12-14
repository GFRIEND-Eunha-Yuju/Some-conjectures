import Q473.HeightBridge.GradedSections
import Q473.HeightBridge.AffineEvaluation

/-!
# Evaluating graded sections at points given by homogeneous coordinates

The factorization of a rational point through the standard affine chart
identifies its stalk evaluation with the homomorphism of coordinate rings.
This computes the value of every regular fraction from one point identity.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a section through any affine chart whose coordinate-ring
isomorphism induces the chosen scheme isomorphism. -/
theorem chart_germ_evaluation {X : Scheme} {A B : CommRingCat} [IsLocalRing B]
    (U : X.Opens) (e : U.toScheme ≅ Spec A) (b : A ≅ Γ(X, U))
    (he : e.hom = U.toSpecΓ ≫ Spec.map b.hom)
    (r : Spec B ⟶ X) (ρ : A ⟶ B)
    (hr : r = Spec.map ρ ≫ e.inv ≫ U.ι) (hp : r (IsLocalRing.closedPoint B) ∈ U) :
    X.presheaf.germ U _ hp ≫ Scheme.stalkClosedPointTo r = b.inv ≫ ρ := by
  have hfactor : Spec.map (Scheme.stalkClosedPointTo r) ≫
      U.fromSpecStalkOfMem _ hp = Spec.map ρ ≫ e.inv := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Category.assoc]
    exact hr
  have hmap : e.inv ≫ U.toSpecΓ = Spec.map b.inv := by
    rw [Iso.inv_comp_eq, he, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  apply Spec.map_injective
  rw [Spec.map_comp, ← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    ← Category.assoc, hfactor, Category.assoc, hmap, Spec.map_comp]

variable {P D k S : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜]
    (q : MvPolynomial D k →ₐ[k] S) {d : ℕ} {Q : MvPolynomial D k}
    (hQ : q Q ∈ 𝒜 d) (hd : 0 < d)

/-- Restrict evaluation on the localization to its degree-zero part. -/
def gradedChartHom (Q : MvPolynomial D k) (ev : Localization.Away (q Q) →+* k) :
    CommRingCat.of (HomogeneousLocalization.Away 𝒜 (q Q)) ⟶ CommRingCat.of k :=
  CommRingCat.ofHom (ev.comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 (q Q)) (Localization.Away (q Q))))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a regular section by pulling the point back to the affine chart. -/
theorem eval_graded_section [IsIntegral (Proj 𝒜)]
    [Nonempty (Proj.basicOpen 𝒜 (q Q))]
    (rational : P → (Spec (CommRingCat.of k) ⟶ Proj 𝒜)) (p : P)
    (ev : Localization.Away (q Q) →+* k)
    (hp : rational p = Spec.map (gradedChartHom 𝒜 q Q ev) ≫ Proj.awayι 𝒜 (q Q) hQ hd)
    (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q))) :
    algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q)) (Proj 𝒜).functionField s ∈
      SchemePoints.R rational p ∧
    residueEval (SchemePoints.R rational) (SchemePoints.φ rational)
      (algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q)) (Proj 𝒜).functionField s) p =
        ev (gradedSectionValue 𝒜 q hQ hd s) := by
  have hmem : SchemePoints.point rational p ∈ Proj.basicOpen 𝒜 (q Q) := by
    unfold SchemePoints.point
    rw [hp, ← Proj.opensRange_awayι 𝒜 (q Q) hQ hd]
    exact ⟨_, rfl⟩
  obtain ⟨hs, he⟩ := SchemePoints.eval_section rational _ p hmem s
  refine ⟨hs, he.trans ?_⟩
  have h := chart_germ_evaluation (Proj.basicOpen 𝒜 (q Q))
    (Proj.basicOpenIsoSpec 𝒜 (q Q) hQ hd) (Proj.basicOpenIsoAway 𝒜 (q Q) hQ hd)
    rfl (rational p) (gradedChartHom 𝒜 q Q ev) hp hmem
  exact congrArg (fun f : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q)) ⟶ CommRingCat.of k =>
    f.hom s) h

/-- The presentation needed by the local budget, obtained from a genuine
section of the standard open. The point condition specifies the chart
of a rational point by its homogeneous coordinates. -/
theorem present_of_proj_chart [IsIntegral (Proj 𝒜)]
    [Nonempty (Proj.basicOpen 𝒜 (q Q))] [Algebra k (Proj 𝒜).functionField]
    (hgrade : ∀ n, 𝒜 n ≤ (MvPolynomial.homogeneousSubmodule D k n).map q.toLinearMap)
    (x : P → D → k) (rational : P → (Spec (CommRingCat.of k) ⟶ Proj 𝒜))
    (ev : ∀ p, MvPolynomial.eval (x p) Q ≠ 0 → Localization.Away (q Q) →+* k)
    (hcoord : ∀ p hp N, ev p hp (algebraMap S _ (q N)) = MvPolynomial.eval (x p) N)
    (hpoint : ∀ p hp, rational p = Spec.map (gradedChartHom 𝒜 q Q (ev p hp)) ≫
      Proj.awayι 𝒜 (q Q) hQ hd)
    (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q))) :
    StandardFraction x (SchemePoints.R rational) (SchemePoints.φ rational) Q d
      (algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 (q Q)) (Proj 𝒜).functionField s) :=
  present_of_graded_section x (SchemePoints.R rational) (SchemePoints.φ rational)
    𝒜 q hQ hd hgrade s ev hcoord _ fun p hp =>
      eval_graded_section 𝒜 q hQ hd rational p (ev p hp) (hpoint p hp) s

end Q473.Height

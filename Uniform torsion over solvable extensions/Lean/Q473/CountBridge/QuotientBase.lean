import Q473.CountBridge.QuotientMap
import Q473.CountBridge.SchemeHeightScalars

noncomputable section

namespace Q473.CountBridge

open AlgebraicGeometry CategoryTheory Graded HomogeneousLocalization Q473.Height

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

section

variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem away_map_constant (f : 𝒜 →+*ᵍ ℬ) (s : A)
    (x : 𝒜 0) (y : ℬ 0) (h : f x.val = y.val) :
    Away.map f s (fromZeroRingHom 𝒜 (Submonoid.powers s) x) =
      fromZeroRingHom ℬ (Submonoid.powers (f s)) y := by
  apply HomogeneousLocalization.val_injective
  have hden : (⟨f 1, by rw [map_one]; exact one_mem _⟩ : Submonoid.powers (f s)) = 1 :=
    Subtype.ext (map_one f)
  exact congrArg₂ (fun (b : B) (d : Submonoid.powers (f s)) => Localization.mk b d) h hden

set_option backward.isDefEq.respectTransparency false in
/-- Compatible maps into degree zero make the induced projective morphism
a morphism over the common base. -/
theorem gradedProjMap_base {k : Type} [CommRing k] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (c : k →+* ↥(𝒜 0)) (c' : k →+* ↥(ℬ 0))
    (hc : ∀ x, f (c x).val = (c' x).val) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c) =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom c') := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc f hf s.1.2 _ s.2.2, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact away_map_constant f s.2.val (c x) (c' x) (hc x)

end

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)]

/-- The homogeneous quotient morphism respects the given constant-polynomial
map on projective space and the canonical structure map on the quotient. -/
theorem quotientProjMap_base
    (c : k →+* ↥(MvPolynomial.homogeneousSubmodule D k 0))
    (hc : ∀ x, (c x).val = MvPolynomial.C x) :
    quotientProjMap I ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule D k) ≫
      Spec.map (CommRingCat.ofHom c) = quotientStructure I := by
  refine gradedProjMap_base (quotientGradedMap I) (quotientIrrelevant I) c
    (quotientConstants I) fun x => ?_
  exact congrArg (Ideal.Quotient.mkₐ k I) (hc x)

end Q473.CountBridge

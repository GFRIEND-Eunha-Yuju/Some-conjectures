import Q473.CountBridge.QuotientMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A surjective graded homomorphism induces a closed immersion on Proj.
On each standard open one lifts the numerator in the degree of the denominator. -/

noncomputable section
namespace Q473.CountBridge

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Q473.Height

set_option backward.isDefEq.respectTransparency.types false

section GradedMap

variable {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)

/-- Taking the component of the required degree after lifting a numerator
gives surjectivity on the degree-zero localizations. -/
theorem awayMap_surjective_of_graded (surj : Function.Surjective f)
    {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) : Function.Surjective (Away.map f s) := by
  intro z
  obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective ℬ (f.2 hs) z
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ 𝒜 (n • d), f a = y := by
    obtain ⟨x, rfl⟩ := surj y
    refine ⟨DirectSum.decompose 𝒜 x (n • d), Subtype.prop _, ?_⟩
    rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hy]
  exact ⟨Away.mk 𝒜 hs n a ha, Away.map_mk f s hs n a ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- The restriction to a positive-degree standard open is the spectrum
of the homomorphism of degree-zero localizations in the two affine charts. -/
theorem projMap_restrict_basicOpen {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ 𝒜 d) :
    Proj.map f hf ∣_ Proj.basicOpen 𝒜 s =
      (Proj.basicOpenIsoSpec ℬ (f s) (f.2 hs) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map f s)) ≫
          (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv := by
  rw [← Iso.inv_comp_eq, ← cancel_mono (Proj.basicOpen 𝒜 s).ι,
    Category.assoc, morphismRestrict_ι, Category.assoc]
  exact Proj.awayι_comp_map f hf hd s hs

set_option backward.isDefEq.respectTransparency false in
/-- Closedness can be tested on all positive-degree standard opens. -/
theorem projMap_closed_of_surjective (surj : Function.Surjective f) :
    IsClosedImmersion (Proj.map f hf) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun s : (Σ i : PNat, 𝒜 i) => Proj.basicOpen 𝒜 s.2) ?_ ?_
  · apply Proj.iSup_basicOpen_eq_top 𝒜 (fun s : (Σ i : PNat, 𝒜 i) => s.2)
    exact (HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr fun i hi x hx =>
      Ideal.subset_span ⟨⟨⟨i, hi⟩, ⟨x, hx⟩⟩, rfl⟩
  · intro s
    rw [projMap_restrict_basicOpen f hf s.1.2 s.2.2]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map f s.2))) :=
      IsClosedImmersion.spec_of_surjective _ (awayMap_surjective_of_graded f surj s.2.2)
    infer_instance

end GradedMap

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)]

/-- The canonical map from the Proj of the homogeneous coordinate ring
is a closed immersion into projective space. -/
theorem quotientProjMap_closed : IsClosedImmersion (quotientProjMap I) :=
  projMap_closed_of_surjective (quotientGradedMap I) (quotientIrrelevant I)
    (quotientGradedMap_surjective I)

end Q473.CountBridge

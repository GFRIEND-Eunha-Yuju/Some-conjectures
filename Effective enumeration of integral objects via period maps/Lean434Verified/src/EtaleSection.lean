import EtaleScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q478.External

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem etale_section_open {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) : IsOpenImmersion s := by
  have h : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    intro A B g hg
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g))
  exact h.of_postcomp s f inferInstance (by rw [hs]; infer_instance)

theorem etale_section_ext {D : Type} [CommRing D] [IsLocalRing D]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of D)) [Etale f]
    (s t : Spec (CommRingCat.of D) ⟶ X) (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _)
    (he : s (IsLocalRing.closedPoint D) = t (IsLocalRing.closedPoint D)) : s = t := by
  haveI := etale_section_open f s hs
  have hr : Set.range t ⊆ Set.range s := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map t.continuous).mem_open
      s.opensRange.2 ⟨_, he⟩
  have hl := IsOpenImmersion.lift_fac s t hr
  have hid : IsOpenImmersion.lift s t hr = 𝟙 _ := by
    simpa only [Category.assoc, hs, Category.comp_id, ht] using
      congrArg (fun u => u ≫ f) hl
  simpa only [hid, Category.id_comp] using hl

theorem etale_scheme_unique_section {D K : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of D)) [Etale f]
    (x : X) (hx : f x = IsLocalRing.closedPoint D) :
    ∃! s : Spec (CommRingCat.of D) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint D) = x := by
  obtain ⟨s, hs, he⟩ := etale_scheme_section (K := K) f x hx
  exact ⟨s, ⟨hs, he⟩, fun t ht => etale_section_ext f t s ht.1 hs (ht.2.trans he.symm)⟩

#print axioms etale_scheme_unique_section
end Q478.External

import Q473.CountBridge.Finiteness
import Q473.CountBridge.Problems

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Height TopologicalSpace

namespace Q473.CountBridge

universe u

/-- For a proper morphism the complement of the image of the non-quasi-finite
    locus contains every point with finite topological fibre. -/
theorem finite_open_of_proper {W B : Scheme.{u}} (w : W ⟶ B) [IsProper w] :
    ∃ U : B.Opens, AlgebraicGeometry.IsFinite (w ∣_ U) ∧
      ∀ b : B, (w ⁻¹' {b}).Finite → b ∈ U := by
  let U : B.Opens := ⟨_, (w.isClosedMap _ w.quasiFiniteLocus.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · have : LocallyQuasiFinite (w ∣_ U) := by
      rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
      ext x
      have hx : w.QuasiFiniteAt ((w ⁻¹ᵁ U).ι x) := by
        by_contra h
        exact x.2 ⟨_, h, rfl⟩
      rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
        Scheme.Hom.quasiFiniteAt_comp_iff] at hx
      simpa using hx
    exact AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite _
  · intro b hb
    suffices ∀ x, w x = b → w.QuasiFiniteAt x by simpa [U, not_imp_not]
    rintro x rfl
    have : Finite (w.fiber (w x)) := (w.fiberHomeo (w x)).finite_iff.mpr hb
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- The same bound works over every field and on all finite topological
    fibres, even in the presence of positive-dimensional fibres elsewhere. -/
theorem proper_finite_fibre_bound {W B : Scheme.{u}} [NoetherianSpace B]
    (w : W ⟶ B) [IsProper w] :
    ∃ d : ℕ, ∀ (k : Type u) [Field k] (b : Spec (CommRingCat.of k) ⟶ B),
      (∀ z, (w ⁻¹' {b z}).Finite) →
      PointBound {a : Spec (CommRingCat.of k) ⟶ W // a ≫ w = b} d := by
  obtain ⟨U, hU, hmem⟩ := finite_open_of_proper w
  have : CompactSpace U.toScheme := NoetherianSpace.compactSpace (U : Set B)
  obtain ⟨d, hd⟩ := finite_fibre_bound (w ∣_ U)
  refine ⟨d, ?_⟩
  intro k _ b hb
  have hr : Set.range b ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨b z, hmem _ (hb z)⟩, rfl⟩
  let c := IsOpenImmersion.lift U.ι b hr
  have hc : c ≫ U.ι = b := IsOpenImmersion.lift_fac _ _ _
  have square := isPullback_morphismRestrict w U
  let lift (a : {a : Spec (CommRingCat.of k) ⟶ W // a ≫ w = b}) :=
    square.lift c a.val (hc.trans a.property.symm)
  apply (hd k c).of_injective (fun a => ⟨lift a, square.lift_fst _ _ _⟩)
  intro a a' h
  apply Subtype.ext
  have he : lift a = lift a' := congrArg Subtype.val h
  exact (square.lift_snd c a.val (hc.trans a.property.symm)).symm.trans
    ((congrArg (fun p => p ≫ (w ⁻¹ᵁ U).ι) he).trans
      (square.lift_snd c a'.val (hc.trans a'.property.symm)))

theorem Problem.bounded_of_proper_finite_fibres {k : Type u} [Field k]
    (P : Problem k) [NoetherianSpace P.B] [IsProper P.x]
    (h : ∀ t ∈ P.parameters, (P.x ⁻¹' {t}).Finite) : P.Bounded := by
  obtain ⟨d, hd⟩ := proper_finite_fibre_bound P.x
  exact ⟨d, fun b => (hd k b.val (fun z => h _ (b.property.2 ⟨z, rfl⟩))).of_injective
    Subtype.val Subtype.val_injective⟩

end Q473.CountBridge

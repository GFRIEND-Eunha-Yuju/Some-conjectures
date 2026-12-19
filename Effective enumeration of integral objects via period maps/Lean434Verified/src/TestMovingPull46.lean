import TestMovingApply45

/-! # Pullback of moving-curve inequalities in arbitrary dimension

Factor the composite of a test curve with the model map through its integral
scheme-theoretic image. On a curve, nonpositive degree is exactly approximability
of the inverse. Only this curve criterion, not cone duality on the ambient space,
is used for the pullback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.Active.Deng.SatSingular
attribute [local instance] IsProjective.isProper
variable {X Y C : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] {S : X.Line} {E : Set X}
include π

/-- Closed tests outside `E` suffice for all integral projective curves mapping
into `X` with image not contained in `E`, including constant maps. -/
theorem moving_degree_nonpos_of_image
    (ht : ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → (numClass S).val t ≤ 0)
    [IsIntegral C] (g : C ⟶ X) [IsProjective (g ≫ π)]
    (dim : topologicalKrullDim C = 1) (ho : ¬ Set.range g ⊆ E) :
    degree (g.lineMap S) ≤ 0 := by
  have := IsProper.of_comp g π
  have hi := isIntegral_image g
  have := IsProjective.of_isClosedImmersion g.imageι
  have := IsProjective.comp g.imageι π
  have : IsProper (g.toImage ≫ g.imageι) := by rw [g.toImage_imageι]; infer_instance
  have := IsProper.of_comp g.toImage g.imageι
  have := Surjective.of_universallyClosed_of_isDominant g.toImage
  have hd : topologicalKrullDim g.image ≤ 1 := by
    rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
    refine iSup_le fun a ↦ ?_
    obtain ⟨c, rfl⟩ := g.toImage.surjective a
    exact (WithBot.coe_mono ((g.imageι ≫ π).height_apply_le g.toImage c)).trans
      ((Scheme.height_le_dim c).trans dim.le)
  have ha : Approximable (g.imageι.lineMap S)⁻¹ := by
    by_cases hpos : 0 < topologicalKrullDim g.image
    · have d := le_antisymm hd ((WithBot.one_le_iff_pos _).mpr hpos)
      let t : Numerical.Test X := ⟨g.image, hi, d, g.imageι, inferInstance⟩
      have h := ht t (by
        intro h
        apply ho
        rintro _ ⟨c, rfl⟩
        apply h
        refine ⟨g.toImage c, ?_⟩
        change (g.toImage ≫ g.imageι) c = g c
        rw [g.toImage_imageι])
      change (degree (g.imageι.lineMap S) : ℝ) ≤ 0 at h
      exact (approximable_dual_iff_degree_nonpos (g.imageι ≫ π) d).mpr (by exact_mod_cast h)
    · have : Subsingleton g.image := by
        rw [Scheme.topologicalKrullDim_eq, Order.krullDim_pos_iff] at hpos
        apply subsingleton_of_forall_eq (genericPoint g.image)
        intro x
        have hx : x ≤ genericPoint g.image := genericPoint_specializes x
        have he : genericPoint g.image ≤ x := by
          by_contra hn
          exact hpos ⟨x, _, lt_of_le_not_ge hx hn⟩
        exact ((Scheme.le_iff_specializes.mp he).antisymm (genericPoint_specializes x)).eq
      exact approximable_of_qEff (big_of_subsingleton _).qEff
  have := QuasiCompact.compactSpace_of_compactSpace (g ≫ π)
  have := quasiSeparatedSpace_of_quasiSeparated (g ≫ π)
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple (g.imageι ≫ π)
  have h := approximable_pull_dominant g.toImage hH.big ha
  rw [map_inv, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, g.toImage_imageι] at h
  exact (approximable_dual_iff_degree_nonpos (g ≫ π) dim).mp h

/-- No extra exceptional components: the inverse image of the original set works. -/
theorem moving_pullback_test
    (ht : ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → (numClass S).val t ≤ 0)
    (f : Y ⟶ X) [IsProjective (f ≫ π)] (t : Numerical.Test Y)
    (ho : ¬ Set.range t.i ⊆ f ⁻¹' E) : (numClass (f.lineMap S)).val t ≤ 0 := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective ((t.i ≫ f) ≫ π) := by rw [Category.assoc]; exact IsProjective.comp ..
  have h := moving_degree_nonpos_of_image π ht (t.i ≫ f) t.dim (by
    intro h
    apply ho
    rintro _ ⟨c, rfl⟩
    exact h ⟨c, rfl⟩)
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at h
  change (degree (t.i.lineMap (f.lineMap S)) : ℝ) ≤ 0
  exact_mod_cast h

/-- One closed subset works for all projective sources, even nondominant ones. -/
theorem NonpositiveOnMoving.exists_pullback (hm : NonpositiveOnMoving X S) :
    ∃ E : Set X, IsClosed E ∧ Eᶜ.Nonempty ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [IsProjective (f ≫ π)],
        ¬ Set.range f ⊆ E → NonpositiveOnMoving Y (f.lineMap S) := by
  obtain ⟨E, hE, hne, ht⟩ := hm
  refine ⟨E, hE, hne, ?_⟩
  intro Y f _ ho
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Set.not_subset.mp ho
  exact ⟨f ⁻¹' E, hE.preimage f.continuous, ⟨y, hy⟩, moving_pullback_test π ht f⟩

/-- The source and target need not be smooth or integral. -/
theorem NonpositiveOnMoving.pullback (hm : NonpositiveOnMoving X S)
    (f : Y ⟶ X) [IsProjective (f ≫ π)] [IsDominant f] :
    NonpositiveOnMoving Y (f.lineMap S) := by
  obtain ⟨E, hE, ⟨x, hx⟩, hp⟩ := hm.exists_pullback π
  exact hp f fun h ↦ hx (closure_minimal h hE (f.denseRange x))

/-- In particular the inequality holds on every projective birational model. -/
theorem NonpositiveOnMoving.pullback_birat (hm : NonpositiveOnMoving X S)
    (f : Y ⟶ X) [IsProjective (f ≫ π)] (hf : Birat f) :
    NonpositiveOnMoving Y (f.lineMap S) := by
  have := hf.isDominant
  exact hm.pullback π f

/-- In any ambient dimension the dual restricts pseudo-effectively to all smooth
integral projective curves and surfaces whose images meet one fixed open set. -/
theorem NonpositiveOnMoving.exists_pullback_dual_low (hm : NonpositiveOnMoving X S) :
    ∃ E : Set X, IsClosed E ∧ Eᶜ.Nonempty ∧
      ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [IsProjective (f ≫ π)] [Smooth (f ≫ π)] [IsIntegral Y],
        ¬ Set.range f ⊆ E → topologicalKrullDim Y ≤ 2 →
          numClass (f.lineMap S⁻¹) ∈ pseudoeffective Y := by
  obtain ⟨E, hE, hne, hp⟩ := hm.exists_pullback π
  refine ⟨E, hE, hne, ?_⟩
  intro Y f _ _ _ ho hd
  rw [map_inv]
  exact (hp f ho).dual_pseudoeffective_low (f ≫ π) hd

#check NonpositiveOnMoving.pullback_birat
#print axioms NonpositiveOnMoving.pullback_birat
#print axioms NonpositiveOnMoving.exists_pullback_dual_low
end Positive.Active.Deng.SatSingular
end

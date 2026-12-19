import WholeAtlasAction
import WholeNodeSaturation
import PositiveNormOpen

/-! # Saturated opens and the restriction of relative normalization -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole

variable {S B X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}

/-- The two coordinates determine the transported point, so an action on the open
already forces the ambient action to preserve it. -/
theorem AtlasAction.saturated_of_hasAction (A : AtlasAction D a π) [Mono (prod.lift π a)]
    [GroupoidLaws D] (O : X.Opens) (hO : HasAction D (O.ι ≫ a) (O.ι ≫ π)) :
    A.Saturated O := by
  have hs : NodeSaturated D (O.ι ≫ a) (O.ι ≫ π) := (nodeSaturated_iff D _ _).mpr hO
  have step {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X} (h : Carries A.act r x y) :
      x ⁻¹ᵁ O ≤ y ⁻¹ᵁ O := by
    obtain ⟨et, es, eb⟩ := A.ends h
    let i := (x ⁻¹ᵁ O).ι
    obtain ⟨z, ha, hπ⟩ := (hs (i ≫ r) (i ≫ x ≫ π)).mp
      ⟨x ∣_ O, by rw [morphismRestrict_ι_assoc, Category.assoc, et], morphismRestrict_ι_assoc ..⟩
    have hz : z ≫ O.ι = i ≫ y := by
      apply (cancel_mono (prod.lift π a)).mp
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst, hπ, eb]
      · simp only [Category.assoc, prod.lift_snd, ha, es]
    intro p hp
    change (i ≫ y) ⟨p, hp⟩ ∈ O
    rw [← hz]
    exact (z ⟨p, hp⟩).property
  have h : Carries A.act (pullback.fst D.t a) (pullback.snd D.t a) A.act :=
    ⟨pullback.condition, by rw [pullback.lift_fst_snd, Category.id_comp]⟩
  exact le_antisymm (step (A.reverse h)) (step h)

/-- The relative normalization of the open immersion is an isomorphism over the open. -/
theorem norm_open_restrict (O : X.Opens) [QuasiCompact O.ι] :
    IsIso (O.ι.fromNormalization ∣_ O) := by
  have := norm_open O.ι
  rw [← (isPullback_morphismRestrict O.ι.fromNormalization O).flip.isoPullback_hom_snd]
  infer_instance

#print axioms AtlasAction.saturated_of_hasAction
#print axioms norm_open_restrict

end Positive.Whole

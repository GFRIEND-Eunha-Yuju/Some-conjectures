import WholeModificationBase
import WholeOpenAction

/-! # Specializing an equivariant finite étale cover and its invariant patch

All three cartesian models are supplied by the caller. The cover is changed
on the whole scheme, while the map to the target is defined on the exact
inverse image of its original open. No flatness of the change of base is
needed; the open in a special fibre is allowed to be empty.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole
noncomputable section

variable {S B B' V V' Y Y' : Scheme.{0}} {D : Atlas S} {t : B' ⟶ B}
  {b : V' ⟶ V} {w : Y' ⟶ Y} {ρ : Y ⟶ B} {ρ' : Y' ⟶ B'}
  {U : V.Opens} {β : V ⟶ D.U} {β' : V' ⟶ D.U}

section OpenMap
variable {τ : V ⟶ B} {τ' : V' ⟶ B'}
  (sv : IsPullback b τ' τ t) (sy : IsPullback w ρ' ρ t)
  (g : U.toScheme ⟶ Y) (eg : g ≫ ρ = U.ι ≫ τ)

/-- Pair the old value of `g` with the new base coordinate. -/
def specializeOpenMap : (b ⁻¹ᵁ U).toScheme ⟶ Y' :=
  sy.lift ((b ∣_ U) ≫ g) ((b ⁻¹ᵁ U).ι ≫ τ') (by
    rw [Category.assoc, eg, morphismRestrict_ι_assoc, sv.w, Category.assoc])

@[reassoc] theorem specializeOpenMap_fst :
    specializeOpenMap sv sy g eg ≫ w = (b ∣_ U) ≫ g :=
  sy.lift_fst ..

@[reassoc] theorem specializeOpenMap_snd :
    specializeOpenMap sv sy g eg ≫ ρ' = (b ⁻¹ᵁ U).ι ≫ τ' :=
  sy.lift_snd ..

/-- This is the actual base change of `g`, not just a commuting square. -/
theorem isPullback_specializeOpenMap :
    IsPullback (b ∣_ U) (specializeOpenMap sv sy g eg) g w := by
  refine IsPullback.of_bot ?_ (specializeOpenMap_fst sv sy g eg).symm sy
  rw [specializeOpenMap_snd, eg]
  exact (isPullback_morphismRestrict b U).paste_vert sv

/-- A map specified separately on the new open agrees with the construction
as soon as it respects the target comparison and the new structure map. -/
theorem specializeOpenMap_unique (f : (b ⁻¹ᵁ U).toScheme ⟶ Y')
    (hw : f ≫ w = (b ∣_ U) ≫ g) (hρ : f ≫ ρ' = (b ⁻¹ᵁ U).ι ≫ τ') :
    f = specializeOpenMap sv sy g eg :=
  sy.hom_ext (hw.trans (specializeOpenMap_fst sv sy g eg).symm)
    (hρ.trans (specializeOpenMap_snd sv sy g eg).symm)

namespace AtlasAction.Equivariant
variable {E : AtlasAction D β τ} {E' : AtlasAction D β' τ'}
  (hb : (E'.compBase t).Equivariant E b)

include hb

/-- Project the two endpoints on the open using the actual restriction of `b`. -/
theorem carries_morphismRestrict {P : Scheme.{0}} {r : P ⟶ D.R}
    {x y : P ⟶ (b ⁻¹ᵁ U).toScheme}
    (h : Carries E'.act r (x ≫ (b ⁻¹ᵁ U).ι) (y ≫ (b ⁻¹ᵁ U).ι)) :
    Carries E.act r ((x ≫ (b ∣_ U)) ≫ U.ι) ((y ≫ (b ∣_ U)) ≫ U.ι) := by
  simpa only [Category.assoc, morphismRestrict_ι] using hb h

/-- The induced actions on the saturated opens are compatible as well. -/
theorem restrict_specialize (hU : E.Saturated U) (hU' : E'.Saturated (b ⁻¹ᵁ U)) :
    ((E'.restrict hU').compBase t).Equivariant (E.restrict hU) (b ∣_ U) := by
  intro P r x y h
  exact (E.carries_restrict_iff hU).mpr
    (hb.carries_morphismRestrict ((E'.carries_restrict_iff hU').mp h))

include sy in
/-- Test an arbitrary compatible map to the specified target on both
projections. The second equality uses that the new action fixes `B'`. -/
theorem invariant_baseChange {g : U.toScheme ⟶ Y} {f : (b ⁻¹ᵁ U).toScheme ⟶ Y'}
    (hg : E.Invariant U g) (hw : f ≫ w = (b ∣_ U) ≫ g)
    (hρ : f ≫ ρ' = (b ⁻¹ᵁ U).ι ≫ τ') : E'.Invariant (b ⁻¹ᵁ U) f := by
  intro P r x y h
  apply sy.hom_ext
  · simpa only [Category.assoc, hw] using hg (hb.carries_morphismRestrict h)
  · simpa only [Category.assoc, hρ] using (E'.ends h).2.2

end AtlasAction.Equivariant
end OpenMap

section Cover
variable {X X' : Scheme.{0}} {a : X ⟶ D.U} {a' : X' ⟶ D.U}
  {π : X ⟶ B} {π' : X' ⟶ B'} {u : X' ⟶ X} {q : V ⟶ X} {q' : V' ⟶ X'}
  {A : AtlasAction D a π} {E : AtlasAction D β (q ≫ π)} {g : U.toScheme ⟶ Y}

/-- The patch remains inside the inverse image of any prescribed window. -/
theorem specialize_patch_le (sq : IsPullback b q' q u) {R : X.Opens}
    (hle : U ≤ q ⁻¹ᵁ R) : b ⁻¹ᵁ U ≤ q' ⁻¹ᵁ (u ⁻¹ᵁ R) := by
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]
  exact b.preimage_mono hle

variable [IsFinite q] [Etale q] [Surjective q]
  (sx : IsPullback u π' π t) (sq : IsPullback b q' q u) (sy : IsPullback w ρ' ρ t)
  (he : E.Equivariant A q) (hU : E.Saturated U) (hg : E.Invariant U g)
  (eg : g ≫ ρ = U.ι ≫ q ≫ π)

include sx sq sy he hU hg eg

/-- Use a previously constructed action on `X'`, for example the action
on a specified modification. The covering action is uniquely determined. -/
theorem specialize_patch_of_equivariant {A' : AtlasAction D a' π'}
    (hu : (A'.compBase t).Equivariant A u) :
    IsFinite q' ∧ Etale q' ∧ Surjective q' ∧
    ∃! E' : AtlasAction D (q' ≫ a') (q' ≫ π'),
      (E'.compBase t).Equivariant E b ∧ E'.Equivariant A' q' ∧
      E'.Saturated (b ⁻¹ᵁ U) ∧
      E'.Invariant (b ⁻¹ᵁ U) (specializeOpenMap (sq.paste_vert sx) sy g eg) := by
  obtain ⟨C, ⟨hb, hc⟩, uniq⟩ := he.existsUnique_baseChange_map sx sq hu
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance,
    MorphismProperty.of_isPullback (P := @Etale) sq inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance,
    C, ⟨hb, hc, hb.saturated_preimage hU, ?_⟩, fun J hJ => uniq J ⟨hJ.1, hJ.2.1⟩⟩
  exact hb.invariant_baseChange sy hg (specializeOpenMap_fst ..) (specializeOpenMap_snd ..)

/-- Specialize the full finite étale surjection, both actions and the invariant
map along an arbitrary `t`. The result retains the comparison square for `g`
and both equivariant projections to the original stage. -/
theorem specialize_patch :
    IsFinite q' ∧ Etale q' ∧ Surjective q' ∧
    ∃ (A' : AtlasAction D (u ≫ a) π') (E' : AtlasAction D (q' ≫ u ≫ a) (q' ≫ π'))
      (g' : (b ⁻¹ᵁ U).toScheme ⟶ Y'),
      (A'.compBase t).Equivariant A u ∧ (E'.compBase t).Equivariant E b ∧
      E'.Equivariant A' q' ∧ E'.Saturated (b ⁻¹ᵁ U) ∧ E'.Invariant (b ⁻¹ᵁ U) g' ∧
      g' ≫ ρ' = (b ⁻¹ᵁ U).ι ≫ q' ≫ π' ∧ IsPullback (b ∣_ U) g' g w := by
  have hu : ((A.baseChange sx).compBase t).Equivariant A u := A.baseChange_equivariant sx
  obtain ⟨hf, het, hs, C, ⟨hb, hc, hsU, hi⟩, _⟩ :=
    specialize_patch_of_equivariant sx sq sy he hU hg eg hu
  exact ⟨hf, het, hs, A.baseChange sx, C, specializeOpenMap (sq.paste_vert sx) sy g eg,
    hu, hb, hc, hsU, hi, specializeOpenMap_snd .., isPullback_specializeOpenMap ..⟩

end Cover

#print axioms specializeOpenMap_unique
#print axioms AtlasAction.Equivariant.restrict_specialize
#print axioms specialize_patch_le
#print axioms specialize_patch_of_equivariant
#print axioms specialize_patch

end
end Positive.Whole

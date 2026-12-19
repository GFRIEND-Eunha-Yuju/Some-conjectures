import PlaceFiber

/-! # Changing the chosen complex embedding in the normalization criterion -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.PlaceFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Keep the scheme and postcompose its structure morphism by the base automorphism. -/
def retag (W : SchFT ℂ) (e : Sp ℂ ≅ Sp ℂ) : SchFT ℂ :=
  letI : IsSFT e.hom := {}
  ⟨W.X, W.π ≫ e.hom⟩

private theorem action_retag {S X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U}
    {p : X ⟶ Sp ℂ} (e : Sp ℂ ≅ Sp ℂ) (h : HasAction D a p) :
    HasAction D a (p ≫ e.hom) := by
  obtain ⟨u, hp, ha⟩ := h
  refine ⟨u, ?_, ha⟩
  rw [← Category.assoc, hp, Category.assoc]

/-- The smooth locus is unchanged because the additional stalk map is an isomorphism. -/
private theorem smoothLocus_retag (W : SchFT ℂ) (e : Sp ℂ ≅ Sp ℂ) :
    (retag W e).π.smoothLocus = W.π.smoothLocus := by
  ext x
  change ((W.π ≫ e.hom).stalkMap x).hom.FormallySmooth ↔ (W.π.stalkMap x).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp,
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso]

/-- Apply the normal step at the changed embedding, leaving the cover over the retagged node. -/
theorem normal_retag {S : Scheme.{0}} {D : Atlas S} {σ : Sp ℂ ⟶ S} (e : Sp ℂ ≅ Sp ℂ)
    (h : NormalStepAt D (e.hom ≫ σ)) :
    ∀ (W : SchFT ℂ) (a : W.X ⟶ D.U), W.π ≫ σ = a ≫ D.p →
      AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
      HasAction D a W.π → IsClosedImmersion (prod.lift W.π a) →
      ∀ (V : W.X.Opens) [QuasiCompact V.ι] [IsFinite V.ι.fromNormalization],
      V = W.π.smoothLocus → IsDominant V.ι → Smooth (V.ι ≫ W.π) →
      HasAction D (V.ι ≫ a) (V.ι ≫ W.π) → nnNormal V.ι.normalization →
      CoverOnNormal (D := D) (retag W e.symm) _ (normMap (retag W e.symm) V) a V := by
  intro W a hw hred hd hx hc V hq hf hu hi hs hy hn
  have hbase : (retag W e.symm).π ≫ e.hom ≫ σ = a ≫ D.p := by
    change (W.π ≫ e.inv) ≫ e.hom ≫ σ = a ≫ D.p
    rw [Category.assoc, e.inv_hom_id_assoc, hw]
  have act : HasAction D a (retag W e.symm).π := action_retag e.symm hx
  have closed : IsClosedImmersion (prod.lift (retag W e.symm).π a) := by
    have c : IsClosedImmersion (prod.lift W.π a ≫ prod.map e.inv (𝟙 D.U)) := by infer_instance
    rw [prod.lift_map, Category.comp_id] at c
    exact c
  have sm : Smooth (V.ι ≫ (retag W e.symm).π) := by
    change Smooth (V.ι ≫ W.π ≫ e.inv)
    rw [← Category.assoc]
    infer_instance
  have actV : HasAction D (V.ι ≫ a) (V.ι ≫ (retag W e.symm).π) := by
    change HasAction D (V.ι ≫ a) (V.ι ≫ W.π ≫ e.inv)
    rw [← Category.assoc]
    exact action_retag e.symm hy
  exact h (retag W e.symm) a hbase hred hd act closed V
    (hu.trans (smoothLocus_retag W e.symm).symm) hi sm actV hn
    (norm_action_etale (D := D) a (retag W e.symm).π V.ι act actV)

#print axioms retag
#print axioms normal_retag
end
end Positive.PlaceFiber

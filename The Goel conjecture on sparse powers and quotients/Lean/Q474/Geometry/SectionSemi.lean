import Q474.Geometry.CoordinateProducts
import Q474.Geometry.IdealRatio
import Q474.Geometry.FiniteHeightSemi

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta (HasNormalCrossings)
open OAI.NumberTheory.Vojta.Geometry
open Q474.Decision Q474.Decision.FieldCode
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data
set_option synthInstance.maxSize 4000


variable {K : Type} [Field K] {Y : SchFT K} [IsIntegral Y.X] {s t : Shape} {n m : ℕ}

def productRatio (g : Y ⟶ target t (base (Sp K))) (I J : Y.X.IdealSheafData) : Prop :=
  idealNonzero I ∧ idealNonzero J ∧ idealRatio g I J

theorem sectionTest_iff_ratio (f : Y ⟶ target s (base (Sp K)))
    (g : Y ⟶ target t (base (Sp K))) (r : projectiveArrow Y n) (u : projectiveArrow Y m)
    (d k : ℕ) (hg : IsClosedImmersion g.hom) :
    sectionTest f g r u d k ↔
      ∃ (i : Fin s.n) (j : Fin t.n) (a : Fin n) (b : Fin m),
      productRatio g ((coordinateIdeal r a)^(d*k))
        ((coordinateIdeal u b)^(d*k) * (coordinateIdeal f i)^k * coordinateIdeal g j) := by
  rw [sectionTest_iff_products]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := exists_coordinate_nonzero f
    obtain ⟨j,hj⟩ := exists_coordinate_nonzero g
    obtain ⟨a,ha⟩ := exists_coordinate_nonzero r
    obtain ⟨b,hb⟩ := exists_coordinate_nonzero u
    have hp := positive_product_nonzero r a d k ha
    have hn := negative_product_nonzero f g u i j b d k hi hj hb
    exact ⟨i,j,a,b,hp,hn,(idealRatio_iff g hg (positive_product_cuts r a d k)
      (negative_product_cuts f g u i j b d k) hp hn).mpr h⟩
  · rintro ⟨i,j,a,b,hp,hn,H⟩
    exact (idealRatio_iff g hg (positive_product_cuts r a d k)
      (negative_product_cuts f g u i j b d k) hp hn).mp H

set_option maxHeartbeats 3500000 in
theorem section_semi : SectionSemi := by
  unfold SectionSemi
  eff_intro' K Y s t f g n m r u d k hy hs hp hg
  rw [sectionTest_iff_ratio f g r u d k hg]
  eff_have : INPUT (I J : Y.X.IdealSheafData), semi (productRatio g I J)
  · eff_intro I J
    unfold productRatio
    eff_apply can_semi_and
    · eff_apply semi_idealNonzero K Y I hy <;> eff
    eff_intro _
    eff_apply can_semi_and
    · eff_apply semi_idealNonzero K Y J hy <;> eff
    eff_intro _
    eff_apply semi_idealRatio K Y t g I J hy <;> eff
  eff_have : INPUT (i : Fin s.n) (j : Fin t.n) (a : Fin n) (b : Fin m),
      semi (productRatio g ((coordinateIdeal r a)^(d*k))
        ((coordinateIdeal u b)^(d*k) * (coordinateIdeal f i)^k * coordinateIdeal g j))
  · eff_intro i j a b
    eff_have : getE ((coordinateIdeal r a)^(d*k)) ∧ₑ
        getE ((coordinateIdeal u b)^(d*k) * (coordinateIdeal f i)^k * coordinateIdeal g j)
    · eff_apply coordinate_products_data K Y s t f g n m r u i j a b d k <;> eff
    eff
  eff

end
end Q474.Geometry

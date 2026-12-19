import IntegralOverlap

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech

universe u

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S)
  {p : Y ⟶ S} {q : Z ⟶ S} {r : W ⟶ S}

noncomputable def restrictMap (g : Y ⟶ Z) (hg : g ≫ q = p) :
    pullback f p ⟶ pullback f q :=
  pullback.lift (pullback.fst f p) (pullback.snd f p ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])

@[reassoc (attr := simp)]
theorem restrictMap_fst (g : Y ⟶ Z) (hg : g ≫ q = p) :
    restrictMap f g hg ≫ pullback.fst f q = pullback.fst f p := by
  unfold restrictMap
  exact pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem restrictMap_snd (g : Y ⟶ Z) (hg : g ≫ q = p) :
    restrictMap f g hg ≫ pullback.snd f q = pullback.snd f p ≫ g := by
  unfold restrictMap
  exact pullback.lift_snd ..

@[simp]
theorem restrictMap_id (p : Y ⟶ S) :
    restrictMap f (𝟙 Y) (Category.id_comp p) = 𝟙 (pullback f p) := by
  apply pullback.hom_ext <;> simp

theorem restrictMap_comp (g : Y ⟶ Z) (hg : g ≫ q = p) (k : Z ⟶ W)
    (hk : k ≫ r = q) :
    restrictMap f g hg ≫ restrictMap f k hk =
      restrictMap f (p := p) (q := r) (g ≫ k) (by rw [Category.assoc, hk, hg]) := by
  apply pullback.hom_ext <;> simp

end Bridge434.Cech

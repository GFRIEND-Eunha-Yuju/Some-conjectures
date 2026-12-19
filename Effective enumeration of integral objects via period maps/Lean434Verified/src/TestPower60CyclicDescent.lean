import TestPower60Cyclic
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! Descent of the root and its universal property for an open cover.
Raw sections are glued stalk by stalk. The uniqueness for test morphisms is used
on intersections, not merely at field-valued points. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X Y U V T : Scheme.{0}} {M : X.Line} {m : ℕ} {s : X.Raw}
  {p : Y ⟶ X} {t : Y.Raw} {i : U ⟶ X} {q : V ⟶ U} {v : V ⟶ Y}

lemma raw_ext (𝒰 : Y.OpenCover) {a b : Y.Raw}
    (h : ∀ i, (𝒰.f i).rawMap a = (𝒰.f i).rawMap b) : a = b := by
  funext y
  have hy : ∃ i, y ∈ Set.range (𝒰.f i) := ⟨_, 𝒰.covers y⟩
  obtain ⟨i, z, rfl⟩ := hy
  exact ((𝒰.f i).bijective_mapOs z).injective (congrFun (h i) z)

/-- Stalkwise descent of arbitrary raw sections. No condition on the sections
outside the image of their corresponding open immersion is used. -/
lemma glue_raw (𝒰 : Y.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected]
    (a : ∀ i, (𝒰.X i).Raw)
    (h : ∀ {i j : 𝒰.I₀} (e : i ⟶ j), (𝒰.trans e).rawMap (a j) = a i) :
    ∃ t : Y.Raw, ∀ i, (𝒰.f i).rawMap t = a i := by
  choose b hb using fun i ↦ (𝒰.f i).rawMap_surjective (a i)
  have res {i j : 𝒰.I₀} (e : i ⟶ j) : (𝒰.f i).rawMap (b j) = a i := by
    rw [← 𝒰.trans_map e, Scheme.Hom.comp_rawMap, RingHom.comp_apply, hb, h e]
  have agree (i j : 𝒰.I₀) (y : Y) (hi : y ∈ Set.range (𝒰.f i))
      (hj : y ∈ Set.range (𝒰.f j)) : b i y = b j y := by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨x', hx'⟩ := hj
    obtain ⟨k, f, g, z, hz, _⟩ := 𝒰.exists_of_f_eq_f x x' (hx.trans hx'.symm)
    have he : b i (𝒰.f k z) = b j (𝒰.f k z) :=
      ((𝒰.f k).bijective_mapOs z).injective (congrFun ((res f).trans (res g).symm) z)
    rwa [← 𝒰.trans_map f, Scheme.Hom.comp_apply, hz, hx] at he
  refine ⟨fun y ↦ b (𝒰.idx y) y, fun i ↦ ?_⟩
  rw [← hb i]
  funext x
  exact congrArg ((𝒰.f i).mapOs x) (agree _ i _ (𝒰.covers _) ⟨x, rfl⟩)

lemma root_of_cover (𝒰 : Y.OpenCover)
    (h : ∀ i, Root M m s (𝒰.f i ≫ p) ((𝒰.f i).rawMap t)) : Root M m s p t := by
  constructor
  · intro y
    have hy : ∃ i, y ∈ Set.range (𝒰.f i) := ⟨_, 𝒰.covers y⟩
    obtain ⟨i, z, rfl⟩ := hy
    apply (LineBundle.regAt_pull_iff (𝒰.f i) z).mp
    have hr := (h i).reg z
    rw [Scheme.Hom.comp_lineMap] at hr
    exact hr
  · apply raw_ext 𝒰
    intro i
    rw [map_pow, (h i).pow, Scheme.Hom.comp_rawMap, RingHom.comp_apply]

/-- A representing pullback chart already solves the lifting problem into the
ambient scheme whenever the given base map factors through that chart. -/
lemma lift_over (sq : IsPullback v q p i)
    (h : Represents (i.lineMap M) m (i.rawMap s) q (v.rawMap t))
    (r : T ⟶ U) {a : T.Raw} (ha : Root M m s (r ≫ i) a) :
    ∃! g : T ⟶ Y, g ≫ p = r ≫ i ∧ g.rawMap t = a := by
  obtain ⟨d, ⟨ed, hd⟩, _⟩ := h.lift r a ((root_comp_iff r i a).mp ha)
  refine ⟨d ≫ v, ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ed],
    by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, hd]⟩, ?_⟩
  rintro g ⟨eg, hg⟩
  have eq : sq.lift g r eg = d := by
    apply h.hom_ext
    · rw [sq.lift_snd, ed]
    · rw [hd, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, sq.lift_fst, hg]
  rw [← eq, sq.lift_fst]

private lemma glue_lifts (𝒱 : T.OpenCover) (f : T ⟶ X) (a : T.Raw)
    (H : ∀ (i : 𝒱.I₀) {B : Scheme.{0}} (k : B ⟶ 𝒱.X i),
      ∃! g : B ⟶ Y, g ≫ p = (k ≫ 𝒱.f i) ≫ f ∧ g.rawMap t = (k ≫ 𝒱.f i).rawMap a) :
    ∃! g : T ⟶ Y, g ≫ p = f ∧ g.rawMap t = a := by
  have h (i : 𝒱.I₀) : ∃! g : 𝒱.X i ⟶ Y, g ≫ p = 𝒱.f i ≫ f ∧ g.rawMap t = (𝒱.f i).rawMap a := by
    simpa only [Category.id_comp] using H i (𝟙 _)
  choose g hg using fun i ↦ (h i).exists
  have comp (i j : 𝒱.I₀) : pullback.fst (𝒱.f i) (𝒱.f j) ≫ g i =
      pullback.snd (𝒱.f i) (𝒱.f j) ≫ g j := by
    apply (H i (pullback.fst (𝒱.f i) (𝒱.f j))).unique
    · exact ⟨by rw [Category.assoc, (hg i).1, Category.assoc],
        by rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply, (hg i).2]; rfl⟩
    · rw [pullback.condition]
      exact ⟨by rw [Category.assoc, (hg j).1, Category.assoc],
        by rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply, (hg j).2]; rfl⟩
  refine ⟨𝒱.glueMorphisms g comp, ⟨?_, ?_⟩, ?_⟩
  · apply 𝒱.hom_ext
    intro i
    rw [← Category.assoc, 𝒱.ι_glueMorphisms, (hg i).1]
  · apply raw_ext 𝒱
    intro i
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, 𝒱.ι_glueMorphisms, (hg i).2]
  · rintro k ⟨ek, hk⟩
    apply 𝒱.hom_ext
    intro i
    rw [𝒱.ι_glueMorphisms]
    exact (h i).unique ⟨by rw [Category.assoc, ek],
      by rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, hk]⟩ (hg i)

/-- Local representability in actual Cartesian squares implies the full
universal property on arbitrary test schemes. -/
lemma represents_of_cover (𝒰 : X.OpenCover) (ht : Root M m s p t)
    (H : ∀ i, ∃ (B : Scheme.{0}) (v : B ⟶ Y) (q : B ⟶ 𝒰.X i),
      IsPullback v q p (𝒰.f i) ∧
      Represents ((𝒰.f i).lineMap M) m ((𝒰.f i).rawMap s) q (v.rawMap t)) :
    Represents M m s p t := by
  refine ⟨ht, ?_⟩
  intro T f a ha
  apply glue_lifts (𝒰.pullback₁ f)
  intro i B k
  obtain ⟨Z, v, q, sq, rep⟩ := H i
  change ∃! g : B ⟶ Y, g ≫ p = (k ≫ pullback.fst f (𝒰.f i)) ≫ f ∧
    g.rawMap t = (k ≫ pullback.fst f (𝒰.f i)).rawMap a
  have hb := ha.pull (k ≫ pullback.fst f (𝒰.f i))
  rw [Category.assoc, pullback.condition, ← Category.assoc] at hb ⊢
  exact lift_over sq rep _ hb

#print axioms glue_raw
#print axioms root_of_cover
#print axioms represents_of_cover
end Q478.Power60.Cyclic

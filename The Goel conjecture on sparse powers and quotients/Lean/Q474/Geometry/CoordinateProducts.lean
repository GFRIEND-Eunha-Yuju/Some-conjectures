import Q474.Geometry.FiniteHeightData
import Q474.Geometry.CoordinateIdeal
import Q474.Geometry.IdealNonzero

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Vojta.Geometry
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data coordinateIdeal_data

variable {K : Type} [Field K] {Y : SchFT K} {s t : Shape} {n m : ℕ}

def coordinateSection (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n) : Y.X.Raw :=
  (coordMap f).rawMap (PSpace.X (s.enum.symm i))

theorem coordinateCuts (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n) :
    Cuts (coordinateIdeal f i) (coordLine f) (coordinateSection f i) := by
  refine ⟨(PSpace.reg_X _).pull (coordMap f),fun x => ?_⟩
  rw [coordinateIdeal_stalk,coordinateSection,coordMap,Scheme.Hom.comp_rawMap,RingHom.comp_apply]

theorem exists_coordinate_nonzero [IsIntegral Y.X] (f : Y ⟶ target s (base (Sp K))) :
    ∃ i, idealNonzero (coordinateIdeal f i) := by
  obtain ⟨i,hi⟩ := (PSpace.generates_pull_X (coordMap f)).exists_isUnit (genericPoint Y.X)
  refine ⟨s.enum i,(idealNonzero_iff (coordinateCuts f (s.enum i))).mpr ?_⟩
  rw [coordinateSection,Equiv.symm_apply_apply]
  exact ((PSpace.reg_X i).pull (coordMap f) (genericPoint Y.X)).atGen_ne_zero hi

theorem coordinate_power_cuts (f : Y ⟶ target s (base (Sp K))) (i : Fin s.n) (k : ℕ) :
    Cuts ((coordinateIdeal f i)^k) ((coordLine f)^k) ((coordinateSection f i)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Cuts.top
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul (coordinateCuts f i)

theorem sectionTest_iff_products (f : Y ⟶ target s (base (Sp K)))
    (g : Y ⟶ target t (base (Sp K))) (r : projectiveArrow Y n) (u : projectiveArrow Y m)
    (d k : ℕ) :
    sectionTest f g r u d k ↔
      Eff (arrowLine r^(d*k) / (arrowLine u^(d*k) * coordLine f^k * coordLine g)) := by
  unfold sectionTest
  simp only [div_eq_mul_inv,mul_pow,inv_pow,← pow_mul,mul_inv,mul_assoc]

theorem positive_product_cuts (r : projectiveArrow Y n) (a : Fin n) (d k : ℕ) :
    Cuts ((coordinateIdeal r a)^(d*k)) (arrowLine r^(d*k)) ((coordinateSection r a)^(d*k)) :=
  coordinate_power_cuts r a (d*k)

theorem negative_product_cuts (f : Y ⟶ target s (base (Sp K)))
    (g : Y ⟶ target t (base (Sp K))) (u : projectiveArrow Y m)
    (i : Fin s.n) (j : Fin t.n) (b : Fin m) (d k : ℕ) :
    Cuts ((coordinateIdeal u b)^(d*k) * (coordinateIdeal f i)^k * coordinateIdeal g j)
      (arrowLine u^(d*k) * coordLine f^k * coordLine g)
      ((coordinateSection u b)^(d*k) * (coordinateSection f i)^k * coordinateSection g j) :=
  ((coordinate_power_cuts u b (d*k)).mul (coordinate_power_cuts f i k)).mul (coordinateCuts g j)

theorem positive_product_nonzero [IsIntegral Y.X] (r : projectiveArrow Y n)
    (a : Fin n) (d k : ℕ) (ha : idealNonzero (coordinateIdeal r a)) :
    idealNonzero ((coordinateIdeal r a)^(d*k)) := by
  rw [idealNonzero_iff (positive_product_cuts r a d k),map_pow]
  exact pow_ne_zero _ ((idealNonzero_iff (coordinateCuts r a)).mp ha)

theorem negative_product_nonzero [IsIntegral Y.X] (f : Y ⟶ target s (base (Sp K)))
    (g : Y ⟶ target t (base (Sp K))) (u : projectiveArrow Y m)
    (i : Fin s.n) (j : Fin t.n) (b : Fin m) (d k : ℕ)
    (hi : idealNonzero (coordinateIdeal f i)) (hj : idealNonzero (coordinateIdeal g j))
    (hb : idealNonzero (coordinateIdeal u b)) :
    idealNonzero ((coordinateIdeal u b)^(d*k) * (coordinateIdeal f i)^k * coordinateIdeal g j) := by
  rw [idealNonzero_iff (negative_product_cuts f g u i j b d k),map_mul,map_mul,map_pow,map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((idealNonzero_iff (coordinateCuts u b)).mp hb))
    (pow_ne_zero _ ((idealNonzero_iff (coordinateCuts f i)).mp hi)))
      ((idealNonzero_iff (coordinateCuts g j)).mp hj)

set_option maxHeartbeats 2500000 in
theorem coordinate_products_data :
    Can (EFIELD k, ESCH k V, INPUT (s t : Shape) (f : V ⟶ target s (base (Sp k)))
      (g : V ⟶ target t (base (Sp k))) (n m : ℕ) (r : projectiveArrow V n)
      (u : projectiveArrow V m) (i : Fin s.n) (j : Fin t.n) (a : Fin n) (b : Fin m)
      (d l : ℕ), getE ((coordinateIdeal r a)^(d*l)) ∧ₑ
        getE ((coordinateIdeal u b)^(d*l) * (coordinateIdeal f i)^l * coordinateIdeal g j)) := by
  eff_intro' k V s t f g n m r u i j a b d l
  eff_have : getE (coordinateIdeal r a)
  · eff_apply coordinateIdeal_data k V (finShape n) r a
    all_goals first | eff | (eff_change getE (a : Fin n); eff)
  eff_have : getE (coordinateIdeal u b)
  · eff_apply coordinateIdeal_data k V (finShape m) u b
    all_goals first | eff | (eff_change getE (b : Fin m); eff)
  eff

end
end Q474.Geometry

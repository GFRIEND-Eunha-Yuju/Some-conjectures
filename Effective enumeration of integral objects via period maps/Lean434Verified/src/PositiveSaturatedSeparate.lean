import PositiveSaturatedChart
import PositiveSaturatedBasic
import PositiveSaturatedLift
import PositiveSaturatedPoly

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

theorem separate_bad_source (f : Eqns k) (y : Spec (CommRingCat.of qbar) ⟶ D.U)
    (r : Spec (CommRingCat.of qbar) ⟶ D.R) (hr : r ≫ D.t = y)
    (p : MvPolynomial (Fin k) qbar) (hp : p ∈ f)
    (hn : aeval (coordinates T (r ≫ D.s)) p ≠ 0) :
    ∃ q : MvPolynomial (Fin k) qbar,
      (∀ v ∈ core T f, aeval v q = 0) ∧ aeval (coordinates T y) q ≠ 0 := by
  let a := pullback.fst D.t (chartProjection T)
  let c := pullback.snd D.t (chartProjection T)
  have ac : a ≫ D.t = c ≫ chartProjection T := pullback.condition
  obtain ⟨W, hw⟩ := exists_poly_open (c ≫ scalarProjection U) (a ≫ D.s ≫ T.u.hom) T.l p
  have hm (z : Spec (CommRingCat.of qbar) ⟶ D.U)
      (u : Spec (CommRingCat.of qbar) ⟶ pullback D.t (chartProjection T))
      (hu : u ≫ c = chartPoint T z) :
      u default ∈ W ↔ aeval (coordinates T ((u ≫ a) ≫ D.s)) p ≠ 0 := by
    have h : u ≫ c ≫ scalarProjection U = 𝟙 _ := by
      rw [← Category.assoc, hu, chartPoint_scalar]
    change u default ∈ W ↔ aeval (fun j =>
      (Spec.preimage (((u ≫ a) ≫ D.s) ≫ T.u.hom)).hom (T.l j)) p ≠ 0
    simpa only [Category.assoc] using hw u h
  let u := pullback.lift r (chartPoint T y) (hr.trans (chartPoint_proj T y).symm)
  have hu : u ≫ c = chartPoint T y := pullback.lift_snd ..
  have ha : u ≫ a = r := pullback.lift_fst ..
  have hw' : u default ∈ W := (hm y u hu).mpr (by rw [ha]; exact hn)
  have hc : chartPoint T y default ∈ c '' (W : Set ↥(pullback D.t (chartProjection T))) := by
    exact ⟨u default, hw', by rw [← Scheme.Hom.comp_apply, hu]⟩
  haveI : Etale c := by unfold c; infer_instance
  obtain ⟨t, ht, hO⟩ := basic_at_point _ (c.isOpenMap _ W.2) (chartPoint T y) hc
  obtain ⟨q, hq⟩ := chart_polynomial T t
  refine ⟨q, ?_, by rw [hq]; exact ht⟩
  rintro _ ⟨z, rfl, hz⟩
  rw [hq]
  by_contra h
  obtain ⟨v, hv, hvW⟩ := lift_open_point c (chartPoint T z) W (hO _ h)
  have hvt : (v ≫ a) ≫ D.t = z := by
    rw [Category.assoc, ac, ← Category.assoc, hv, chartPoint_proj]
  exact (hm z v hv).mp hvW (hz _ ⟨v ≫ a, rfl, hvt⟩ p hp)

#print axioms separate_bad_source
end
end Positive

import TestKlt56Euler

/-! # One refinement works for all prime operators -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Positive.ResolutionAnalytic
open OAI.NumberTheory.Transcendence.Geo Positive.PathGeneration Positive.PathGeneration.AtlasReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1500000
namespace Positive.TheoremSix.Klt56
open KltDescent
open private lift_operator from TestKltGeometry44SNC
variable {Y A Z T : Scheme.{0}}

/-- Base change a prime action below the detector. No equivariance of the
chosen modification `q` is required. -/
theorem branch_dvd (q : Z ⟶ Y) [IsProjective q] [Surjective q] (e : A ⟶ Y)
    (u : A ⟶ T) [IsProjective u] (t : T.pt ℂ) (a : A.pt ℂ) (ha : u.pt a = t)
    (l : ℕ) (hl : l.Prime) (d : End A) (de : d ≫ e = e) (ord : orderOf d = l)
    (free : ∀ z : A.pt ℂ, d.pt z ≠ z) (pres : ∀ z : A.pt ℂ, u.pt z = t → u.pt (d.pt z) = t)
    [Nonempty ↥(red (pullback (pullback.snd q e ≫ u) t.hom))] :
    let v := pullback.snd q e ≫ u
    (l : ℤ) ∣ euler (ι (pullback v t.hom) ≫ pullback.snd v t.hom) := by
  let m := pullback.snd q e
  intro v
  have : IsProjective m := inferInstance
  have : Surjective m := inferInstance
  have := IsProjective.isProper m
  have : IsProjective v := IsProjective.comp m u
  obtain ⟨b,hb⟩ := m.ac_surjective a
  have bt : v.pt b = t := by rw [Scheme.pt.pt_comp,hb,ha]
  have pow : d ^ l = 1 := ord ▸ pow_orderOf_eq_one d
  obtain ⟨D,_,dm,powD⟩ := lift_operator q e d de l pow
  refine prime_dvd_euler v t b bt D l hl powD (fun z eq ↦ ?_) (fun z hz ↦ ?_)
  · apply free (m.pt z)
    rw [← Scheme.pt.pt_comp,← dm,Scheme.pt.pt_comp,eq]
  · have md : m.pt (D.pt z) = d.pt (m.pt z) := by
      rw [← Scheme.pt.pt_comp,dm,Scheme.pt.pt_comp]
    rw [Scheme.pt.pt_comp,md]
    exact pres (m.pt z) hz

#print axioms branch_dvd
end Positive.TheoremSix.Klt56

import ArithmeticExceptional

/-! # Theorem 7.1: canonical-square order and singularity thresholds

The fixed geometric resolution supplies one actual exceptional prime over every
singular point. Its reflexive bicanonical generator has order -2, hence its
log discrepancy is 0 and its ordinary discrepancy is -1. This identifies the
paper's log-canonical/non-klt conclusion and also records the stronger failure
of canonical and terminal singularities along the singular locus.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open Index Divisorial Singularity Exceptional CanonicalPullback CanonicalClass
open scoped nonZeroDivisors TensorProduct
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

namespace ArithmeticCanonical

/-- The full divisorial log-canonical inequality holds on every smooth
birational model, and at every singular point the same exceptional divisor of
the explicit resolution witnesses failure of klt, canonical, and terminal
thresholds. The last equality is the order of the actual generator of the
reflexive bicanonical stalk, not an auxiliary divisor coefficient. -/
theorem theorem_7_1_geometric_singularity_profile (x : Sp D) :
    (∀ {W : Scheme.{0}} (p : W ⟶ Sp D) [Smooth (p ≫ πX)]
      (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W),
      Order.coheight z = 1 →
        0 ≤ logDiscrepancy p (Singularity.model_threefold p hb) z) ∧
    (¬ IsRegularLocalRing ((Sp D).Os x) →
      ∃ z : Y, Order.coheight z = 1 ∧ f z ⤳ x ∧
        Order.coheight (f z) = 2 ∧
        logDiscrepancy f Index.smooth z = 0 ∧
        logDiscrepancy f Index.smooth z - 1 = -1 ∧
        ¬ 0 < logDiscrepancy f Index.smooth z ∧
        ¬ 1 ≤ logDiscrepancy f Index.smooth z ∧
        ∀ (K : Type) [Field K] [Algebra (Y.Os z) K] [IsFractionRing (Y.Os z) K]
          (hz : Order.coheight z = 1),
          stalkOrder f Index.smooth z hz
            (CanonicalPullback.localPull f Index.smooth z K
              (CanonicalPullback.atCentre (f z) CanonicalClass.generator)) =
            WithZero.exp (-2 : ℤ)) := by
  constructor
  · intro W p hs hb z hz
    exact (Divisorial.cone_log_discrepancy_of_birational p
      (Singularity.model_threefold p hb) hb z hz).2.2.2.2
  · intro hx
    have hzero : logDiscrepancy f Index.smooth Exceptional.η = 0 :=
      (Divisorial.resolution_log_discrepancy Exceptional.η Exceptional.coheight_eta).1
        Exceptional.generic_spec.mem
    refine ⟨Exceptional.η, Exceptional.coheight_eta,
      (Exceptional.centre_iff x).2 hx, Exceptional.centre_codimension, hzero, ?_, ?_, ?_, ?_⟩
    · rw [hzero]; norm_num
    · rw [hzero]; norm_num
    · rw [hzero]; norm_num
    · intro K _ _ _ hz
      simpa using Exceptional.resolution_order_formula Exceptional.η Exceptional.coheight_eta
        K (CanonicalPullback.atCentre (f Exceptional.η) CanonicalClass.generator)
        (CanonicalPullback.generates_everywhere (f Exceptional.η))

#print axioms theorem_7_1_geometric_singularity_profile

end ArithmeticCanonical
end Q478.Cone.QuotientModel.Resolution.ComplexCharts

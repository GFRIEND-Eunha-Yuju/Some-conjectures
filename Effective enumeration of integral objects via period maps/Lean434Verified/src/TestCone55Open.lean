import TestSeven54Witness
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.Active Positive.Active.RelativeDiagonal Seven53 Divisorial
open ComplexFibre (D)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 6500

/-! Transport of the normal model test along an actual isomorphism of bases.
The model and the prime are not changed. In particular the exceptional divisor
used below remains the original one on the glued resolution. -/
open private ft_X from ConeBirational
open private smooth_neighbourhood from SevenNormalModel

variable {X W Y : Scheme.{0}}

theorem birational_comp (p : W ⟶ X) (e : X ⟶ Y) [IsIso e]
    (hb : Scheme.BirationalOver p (𝟙 X)) : Scheme.BirationalOver (p ≫ e) (𝟙 Y) := by
  refine Scheme.BirationalOver.trans (sY := e) ?_ (e.birationalOver _ _ (Category.comp_id _))
  obtain ⟨a,ha⟩ := hb
  refine ⟨a,?_⟩
  unfold Scheme.PartialIso.IsOver at *
  simpa only [Category.assoc, Category.id_comp, Category.comp_id] using congrArg (· ≫ e) ha

/-- Vanishing order already on the isomorphism locus, including on a
    different presentation of the base. No resolution change is involved. -/
theorem square_zero_on_open (p : W ⟶ Sp D) [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : nnNormal W)
    (z : W) (hz : Order.coheight z = 1) (U : W.Opens) (hu : z ∈ U)
    [IsOpenImmersion (U.ι ≫ p)] : normalSquareOrder p hb hn z hz = 0 := by
  have := ft_X
  obtain ⟨V,hv,hV⟩ := smooth_neighbourhood p z (normal_prime_geometry p hb hn z hz).2.1
  let T := U ⊓ V
  let w : T.toScheme := ⟨z, hu, hv⟩
  have : IsOpenImmersion (T.ι ≫ p) := by
    rw [← W.homOfLE_ι (inf_le_left : T ≤ U),Category.assoc]
    infer_instance
  have : Smooth ((T.ι ≫ p) ≫ πX) := by
    rw [← W.homOfLE_ι (inf_le_right : T ≤ V),Category.assoc,Category.assoc,← Category.assoc V.ι p πX]
    infer_instance
  have := normal_model_integral p hb hn
  have br := (T.birationalOver_of_dense p (T.isOpen.dense ⟨z,hu,hv⟩)).trans hb
  have h := Singularity.model_threefold (T.ι ≫ p) br
  have hx : Order.coheight ((T.ι ≫ p) w) = 1 :=
    (coheight_eq_of_isOpenImmersion _).trans ((coheight_eq_of_isOpenImmersion T.ι).symm.trans hz)
  have eq := normalLogDiscrepancy_restrict (𝟙 (Sp D)) (.refl _) quotient_nnNormal
    (T.ι ≫ p) w hx
  rw [Category.comp_id] at eq
  have he : normalLogDiscrepancy p hb hn z hz = 1 :=
    (normalLogDiscrepancy_restrict p hb hn T.ι w hz h).trans
      ((eq h).symm.trans (quotient_prime_order _ hx).2)
  unfold normalLogDiscrepancy at he
  exact_mod_cast (show (normalSquareOrder p hb hn z hz : ℚ) = 0 by linarith)


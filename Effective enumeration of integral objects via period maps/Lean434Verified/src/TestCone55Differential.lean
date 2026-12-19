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
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open scoped nonZeroDivisors
open private dvr_ord_zero from SevenNormalModel
open cotangent
variable {W : Scheme.{0}}

/-- Compare the raw cotangent determinant with an ordinary Kähler determinant.
The formal chart on the stalk provides both bases, so there is no unit ambiguity. -/
theorem kahler_basis (π : W ⟶ Sp ℂ) (z : W) (hs : π.SmoothAt z) (hd : π.rdim z = 3)
    [Algebra ℂ (W.Os z)] (ha : algebraMap ℂ (W.Os z) = π.spOs z) :
    ∃ (b : Module.Basis (Fin 3) (W.Os z) Ω[W.Os z⁄ℂ])
      (c : Module.Basis (Fin 3) (W.Os z) (cotangent π z)),
      ∀ t : Fin 3 → W.Os z, b.det (KaehlerDifferential.D ℂ (W.Os z) ∘ t) =
        c.det (fun j ↦ dx π z (t j)) := by
  have hh (a : ℂ) : dx π z (algebraMap ℂ (W.Os z) a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [ha, π.spOs_apply, e, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[W.Os z⁄ℂ] →ₗ[W.Os z] cotangent π z,
      ∀ a, u (KaehlerDifferential.D ℂ (W.Os z) a) = dx π z a :=
    Diff.exists_ofKaehler (B := W.Os z) (A := ℂ) (E := (family π).diff.stalk z) hh
  have ht := hs.exists_chart
  rw [hd] at ht
  obtain ⟨v,hv⟩ := ht
  have hc := (Sp.chart_iff.mp hv).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt, ← ha] at hc
  let c := cotangent.basis hv
  let w := c.det.compLinearMap u
  have he (t : Fin 3 → W.Os z) : w (KaehlerDifferential.D ℂ (W.Os z) ∘ t) =
      c.det (fun j ↦ dx π z (t j)) := congrArg c.det (funext fun i => hu (t i))
  have hw : w hc.basis = 1 := by
    have e : ⇑hc.basis = KaehlerDifferential.D ℂ (W.Os z) ∘ v := funext hc.basis_apply
    rw [e,he,show (fun j ↦ dx π z (v j)) = ⇑c from funext fun j ↦ (cotangent.basis_apply hv j).symm]
    exact c.det_self
  refine ⟨hc.basis,c,fun t ↦ ?_⟩
  rw [← he, AlternatingMap.eq_smul_basis_det hc.basis w, hw, one_smul]

theorem kahler_order (p : W ⟶ Sp D) [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (hn : nnNormal W)
    (z : W) (hz : Order.coheight z = 1) [Algebra ℂ (W.Os z)]
    (ha : algebraMap ℂ (W.Os z) = (p ≫ πX).spOs z) :
    ∃ b : Module.Basis (Fin 3) (W.Os z) Ω[W.Os z⁄ℂ],
      let d := b.det (KaehlerDifferential.D ℂ (W.Os z) ∘ (fun j ↦ Glue.ordered p j z))
      d ≠ 0 ∧ delta p z ≠ 0 ∧ normalSquareOrder p hb hn z hz =
        2 * ((Ring.ord (W.Os z) d).toNat : ℤ) - (Ring.ord (W.Os z) (delta p z)).toNat := by
  let : IsDomain (W.Os z) := (hn z).1
  obtain ⟨hd,hs,hr⟩ := normal_prime_geometry p hb hn z hz
  obtain ⟨b,c,hc⟩ := kahler_basis _ _ hs hr ha
  refine ⟨b,?_⟩
  dsimp only
  rw [hc]
  change primeJac p z c ≠ 0 ∧ _ ∧ _ = 2 * ((Ring.ord (W.Os z) (primeJac p z c)).toNat : ℤ) - _
  obtain ⟨hj,hδ,_⟩ := normal_model_bounds p hb hn z hz c
  have h : primeJac p z c ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),dvr_ord_zero] at hj
    exact (lt_irrefl _ hj)
  refine ⟨h,fun e ↦ ?_,?_⟩
  · rw [e,dvr_ord_zero] at hδ
    exact lt_irrefl _ hδ
  · rw [normalSquareOrder_eq _ _ _ _ _ c,primeSquareOrder,
        Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero h)]
    simp [nsmul_eq_mul]

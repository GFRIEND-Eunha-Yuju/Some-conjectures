import TestFraction60Cartier
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! The model of the zero divisor of a regular section on its *original* OAI line. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 Q478.Fraction60 Q478.TheoremSeven.Cone55 OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {H : W.scheme.Line} {t : W.scheme.Raw}
    {E : WeilDivisor W.scheme} {I : W.scheme.IdealSheafData}

/-- No choice of a rationally equivalent divisor: use the colengths of the zero ideal. -/
theorem cut_of_regular_section (ht : H.Reg t) (hne : ∀ x, t x ≠ 0) :
    ∃ E I, Cut W E t I := by
  obtain ⟨I,hi⟩ := exists_ideal_line ht
  have hc := isCartier_line ht (fun x ↦ mem_nonZeroDivisors_of_ne_zero (hne x)) hi
  let m (F : PrimeDivisor W.scheme) : ℤ := (I.colength F.1).toNat
  have : Nonempty I.support.compl := Set.nonempty_coe_sort.mpr hc.dense_compl.nonempty
  have hf := finite_codimOne_outside_open W.scheme I.support.compl
  have fin : (Function.support m).Finite := by
    apply (hf.preimage (Subtype.val_injective (p := fun y : W.scheme ↦
      Order.coheight y = 1)).injOn).subset
    intro F hF
    refine ⟨F.2,fun h ↦ hF ?_⟩
    simp only [m,colength_eq_zero.mpr (show F.1 ∉ I.support from h),ENat.toNat_zero,
      Nat.cast_zero]
  exact ⟨Finsupp.ofSupportFinite m fin,I,hc,hi,fun _ ↦ rfl⟩

/-- The germ of t itself gives the rational frame at x. Normalising a local frame to
one at x is essential: its other values need not define a single rational function. -/
theorem models_of_cut (hn : W.IsNormal) (ht : H.Reg t) (hne : ∀ x, t x ≠ 0)
    (hc : Cut W E t I) : ∃ g : Frames W, Models W E g H ∧ ∀ x, value g t x = 1 := by
  let g : Frames W := fun x ↦ Units.mk0
    (algebraMap (W.scheme.presheaf.stalk x) W.scheme.functionField (t x))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hne x))
  have val (x) : value g t x = 1 := mul_inv_cancel₀ (g x).ne_zero
  have charts : Charts W E g := by
    intro x
    obtain ⟨v,hv,ev⟩ := H.sheets.exists_regAt (1 : W.scheme.𝒪 x)
    have hv' : H.RegAt x v := hv
    have un : IsUnit (v x) := ev.symm ▸ isUnit_one
    let u : W.scheme.Rawˣ := LineBundle.unitize v
    have hu : H.RegAt x u.val := hv'.unitize un
    have ex : u.val x = 1 := (LineBundle.unitize_apply un).trans ev
    have ei : (u⁻¹).val x = 1 := by
      have h : u.val x * (u⁻¹).val x = 1 := congrFun u.mul_inv x
      rwa [ex,one_mul] at h
    let a := (u⁻¹).val * t
    have eq := scalar_locally_constant W.scheme (hu.frame_iff'.mp (ht x))
    obtain ⟨U,hx,hU⟩ := TopSite.exists_open_forall eq
    refine ⟨U,hx,fun F hF ↦ ?_⟩
    have e : algebraMap (W.scheme.presheaf.stalk F.1) W.scheme.functionField (a F.1) =
        (g x).val := by
      have hy := hU F.1 hF
      rw [Pi.mul_apply,Pi.mul_apply,ei,one_mul] at hy
      exact hy
    have uy := Pi.isUnit_iff.mp (u⁻¹).isUnit F.1
    have ha : a F.1 ≠ 0 := fun hz ↦ (g x).ne_zero (e.symm.trans (by rw [hz,map_zero]))
    rw [← e,ord_local W F.1 F.2 ha,← hc.coeff F,colength,hc.stalk,
      ← Ideal.span_singleton_mul_left_unit uy (t F.1)]
    rfl
  obtain ⟨J,hJ⟩ := charts.model hn
  have hreg : J.Reg t := fun x ↦ (hJ.regular x t).mpr
    (Eventually.of_forall fun y ↦ (val y).trans (val x).symm)
  have h1 : (H⁻¹ * J).Reg (1 : W.scheme.Rawˣ).val := by
    apply ht.div (fun x ↦ (hc.cartier.principal x).of_le_span (hc.stalk x).le)
    rw [mul_inv_cancel_left,Units.val_one,mul_one]
    exact hreg
  have he := h1.eq_principalLine
  rw [map_one,inv_mul_eq_one] at he
  exact ⟨g,he.symm ▸ hJ,val⟩

/-- Prime multiplicities detect exactly the support of the effective Cartier ideal. -/
lemma cut_positive_iff (hc : Cut W E t I) (F : PrimeDivisor W.scheme) :
    0 < E F ↔ F.1 ∈ I.support := by
  rw [← hc.coeff F,← colength_pos]
  obtain ⟨n,he⟩ := ENat.ne_top_iff_exists.mp (hc.cartier.colength_lt_top F.2).ne
  rw [← he]
  simp

/-- Also at non-generic points: the support is the union of the prime closures. -/
theorem cut_support_iff (hc : Cut W E t I) (x : W.scheme) :
    x ∈ I.support ↔ ∃ F : PrimeDivisor W.scheme, 0 < E F ∧ x ∈ closure ({F.1} : Set W.scheme) := by
  constructor
  · intro hx
    obtain ⟨y,hxy,hy⟩ := Scheme.IdealSheafData.exists_maximal_ge hx
    exact ⟨⟨y,hc.cartier.coheight hy⟩,(cut_positive_iff hc _).mpr hy.1,
      specializes_iff_mem_closure.mp hxy⟩
  · rintro ⟨F,hF,hx⟩
    exact closure_minimal (singleton_subset_iff.mpr ((cut_positive_iff hc F).mp hF))
      I.support.isClosed hx

#print axioms cut_of_regular_section
#print axioms models_of_cut
#print axioms cut_positive_iff
#print axioms cut_support_iff
end Q478.Power60

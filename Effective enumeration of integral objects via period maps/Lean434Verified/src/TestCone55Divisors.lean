import TestCone55Local
import TestCone55
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 5000

variable (X : ComplexVariety)

/-- Powers of a uniformizer separate every integral regularity threshold. -/
lemma ord_surjective (hn : X.IsNormal) (E : PrimeDivisor X.scheme) (m : ℤ) :
    ∃ v : X.scheme.functionFieldˣ, X.scheme.ord (v : X.scheme.functionField) E.1 = m := by
  have := hn E.1
  have := dvr_stalk_of_normal_codimOne X.scheme E.1 E.2
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.scheme.presheaf.stalk E.1)
  let u := algebraMap (X.scheme.presheaf.stalk E.1) X.scheme.functionField a
  have hu : u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha.ne_zero
  refine ⟨Units.mk0 (u ^ m) (zpow_ne_zero _ hu),?_⟩
  rw [X.scheme.ord_eq_iff E.2 (Units.ne_zero _)]
  change Ring.ordFrac (X.scheme.presheaf.stalk E.1) (u ^ m) = _
  rw [map_zpow₀,show Ring.ordFrac (X.scheme.presheaf.stalk E.1) u = WithZero.exp 1 from
    Ring.ordFrac_irreducible ha]
  rw [← WithZero.exp_zsmul, zsmul_eq_mul, mul_one]
  rfl

lemma divisor_unique (hn : X.IsNormal) {d : ℕ} {ω : RationalTopForms X d}
    {K K' : WeilDivisor X.scheme} (h : IsDivisorOfForm X d ω K) (h' : IsDivisorOfForm X d ω K') :
    K = K' := by
  ext E
  obtain ⟨v,hv⟩ := ord_surjective X hn E (-K E)
  obtain ⟨w,hw⟩ := ord_surjective X hn E (-K' E)
  have a := (h.2 E v).symm.trans (h'.2 E v)
  have b := (h.2 E w).symm.trans (h'.2 E w)
  rw [hv] at a
  rw [hw] at b
  omega

variable (p : X.scheme ⟶ Sp D) [LocallyOfFiniteType p]
  (hb : Scheme.BirationalOver p (𝟙 _)) (hn : X.IsNormal) (e : p ≫ πX = X.structural)

/-- Off the dense partial isomorphism, only finitely many prime divisors remain.
On it the only possible support comes from the principal divisor of δ. -/
lemma finite_orders (hδ : discr X p ≠ 0) (k : PrimeDivisor X.scheme → ℤ)
    (hk : ∀ E, normalSquareOrder p hb (normal_model hn) E.1 E.2 =
      2 * k E - X.scheme.ord (discr X p) E.1) : (Function.support k).Finite := by
  obtain ⟨a,ha⟩ := hb
  change a.iso.hom ≫ a.target.ι ≫ 𝟙 _ = a.source.ι ≫ p at ha
  rw [Category.comp_id] at ha
  have : IsOpenImmersion (a.source.ι ≫ p) := by rw [← ha]; infer_instance
  have : Nonempty a.source := Set.nonempty_coe_sort.mpr a.dense_source.nonempty
  have hf := finite_codimOne_outside_open X.scheme a.source
  have hu := finite_support_ord X.scheme _ hδ
  apply ((hf.preimage (Subtype.val_injective (p := fun x : X.scheme ↦ Order.coheight x = 1)).injOn).union hu).subset
  intro E hE
  by_cases h : E.1 ∈ a.source
  · right
    intro he
    have hs := square_zero_on_open p ⟨a,by simpa only [Scheme.PartialIso.IsOver,Category.comp_id] using ha⟩
      (normal_model hn) E.1 E.2 a.source h
    change X.scheme.ord (discr X p) E.1 = 0 at he
    have hh := hk E
    rw [hs,he] at hh
    exact hE (by omega)
  exact Or.inl ⟨E.2,h⟩

include e in
theorem canonical_exists (hδ : discr X p ≠ 0) (hw : topWedge X (coords X p) ≠ 0) :
    ∃ K : WeilDivisor X.scheme, IsDivisorOfForm X 3 (topWedge X (coords X p)) K ∧
    ∀ E : PrimeDivisor X.scheme, normalSquareOrder p hb (normal_model hn) E.1 E.2 =
      2 * K E - X.scheme.ord (discr X p) E.1 := by
  classical
  choose k hreg hk using fun E ↦ (local_order X p hb hn e E).2.2
  exact ⟨Finsupp.ofSupportFinite k (finite_orders X p hb hn hδ k hk),⟨hw,hreg⟩,hk⟩

include e in
theorem canonical_order {K : WeilDivisor X.scheme}
    (hK : IsDivisorOfForm X 3 (topWedge X (coords X p)) K) (E : PrimeDivisor X.scheme) :
    normalSquareOrder p hb (normal_model hn) E.1 E.2 =
      2 * K E - X.scheme.ord (discr X p) E.1 := by
  obtain ⟨K',h',hk⟩ := canonical_exists X p hb hn e (local_order X p hb hn e E).1 hK.1
  rw [divisor_unique X hn hK h']
  exact hk E

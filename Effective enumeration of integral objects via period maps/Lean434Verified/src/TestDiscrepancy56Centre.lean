import TestDiscrepancy56Forms

/-! A birational map to a normal variety induces isomorphisms of the two
DVRs at every centre above a prime divisor. Hence the two lattices of rational
top forms agree there. No open-set or comparison data are assumed. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

/-- A local domination of a valuation ring in the same field is an equality. -/
lemma local_bijective {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L]
    [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] (f : R →+* S) [IsLocalHom f] (e : K ≃+* L)
    (he : ∀ r, e (algebraMap R K r) = algebraMap S L (f r)) : Function.Bijective f := by
  constructor
  · intro a b hab
    apply IsFractionRing.injective R K
    apply e.injective
    rw [he, he, hab]
  · intro s
    by_cases hs : s = 0
    · exact ⟨0, (map_zero f).trans hs.symm⟩
    have h : algebraMap S L s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hs
    rcases ValuationRing.isInteger_or_isInteger R (e.symm (algebraMap S L s)) with
      ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, IsFractionRing.injective S L (by rw [← he, hr, e.apply_symm_apply])⟩
    have hrs : f r * s = 1 := by
      apply IsFractionRing.injective S L
      rw [map_mul, ← he, hr, map_inv₀, e.apply_symm_apply, inv_mul_cancel₀ h, map_one]
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit f r (isUnit_of_dvd_one ⟨s, hrs.symm⟩)
    refine ⟨↑(u⁻¹), ?_⟩
    calc
      _ = f (↑(u⁻¹) : R) * (f u * s) := by rw [hrs, mul_one]
      _ = s := by rw [← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]

variable {X : ComplexVariety} (hX : X.IsNormal) (Y : BirationalModel X)

lemma induced_at (y : Y.variety.scheme) (r : X.scheme.presheaf.stalk (Y.morphism y)) :
    Y.fieldEquiv (algebraMap _ X.scheme.functionField r) =
      algebraMap _ Y.variety.scheme.functionField (Y.morphism.stalkMap y r) :=
  (DFunLike.congr_fun Y.induced _).trans (functionFieldPullback_stalk Y.morphism y r)

include hX in
theorem centre (y : Y.variety.scheme) (hy : Order.coheight (Y.morphism y) = 1) :
    Order.coheight y = 1 ∧ Function.Bijective (Y.morphism.stalkMap y).hom := by
  have : IsIntegrallyClosed (X.scheme.presheaf.stalk (Y.morphism y)) := hX _
  have : IsDiscreteValuationRing (X.scheme.presheaf.stalk (Y.morphism y)) :=
    dvr_stalk_of_normal_codimOne X.scheme _ hy
  have hb := local_bijective (Y.morphism.stalkMap y).hom Y.fieldEquiv.toRingEquiv (induced_at Y y)
  have h := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hb)
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hy] at h
  exact ⟨by simpa using h.symm, hb⟩

/- Compare the actual OAI stalk lattices via the induced field isomorphism. -/
include hX in
theorem regular_centre (y : Y.variety.scheme) (hy : Order.coheight (Y.morphism y) = 1)
    (d : ℕ) (ω : RationalTopForms X d) :
    RegularAt X d (Y.morphism y) ω ↔
      RegularAt Y.variety d y (fieldPullback Y.fieldEquiv d ω) := by
  let R := X.scheme.presheaf.stalk (Y.morphism y)
  let S := Y.variety.scheme.presheaf.stalk y
  let K := X.scheme.functionField
  let L := Y.variety.scheme.functionField
  let i := IsScalarTower.toAlgHom ℂ R K
  let j := IsScalarTower.toAlgHom ℂ S L
  let a : R ≃ₐ[ℂ] S :=
    { RingEquiv.ofBijective _ (centre hX Y y hy).2 with
      commutes' := by
        intro c
        apply IsFractionRing.injective S L
        change algebraMap S L (Y.morphism.stalkMap y (algebraMap ℂ R c)) = _
        rw [← induced_at, ← IsScalarTower.algebraMap_apply ℂ R K, Y.fieldEquiv.commutes,
          ← IsScalarTower.algebraMap_apply ℂ S L] }
  exact act_lattice d i j a Y.fieldEquiv (induced_at Y y) ω

include hX in
theorem ord_centre (y : Y.variety.scheme) (hy : Order.coheight (Y.morphism y) = 1)
    (t : X.scheme.functionField) (ht : t ≠ 0) :
    Y.variety.scheme.ord (functionFieldPullback Y.morphism t) y = X.scheme.ord t (Y.morphism y) := by
  obtain ⟨hz, hb⟩ := centre hX Y y hy
  let R := X.scheme.presheaf.stalk (Y.morphism y)
  let S := Y.variety.scheme.presheaf.stalk y
  have : IsIntegrallyClosed R := hX _
  have : IsIntegrallyClosed S := Y.normal _
  have : IsDiscreteValuationRing R := dvr_stalk_of_normal_codimOne X.scheme _ hy
  have : IsDiscreteValuationRing S := dvr_stalk_of_normal_codimOne Y.variety.scheme _ hz
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  let v := algebraMap R X.scheme.functionField a
  let q := functionFieldPullback Y.morphism
  have hv : v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha.ne_zero
  have hv' : q v ≠ 0 := (map_ne_zero_iff _ q.injective).mpr hv
  have ht' : q t ≠ 0 := (map_ne_zero_iff _ q.injective).mpr ht
  have h1 : X.scheme.ord v (Y.morphism y) = 1 :=
    (X.scheme.ord_eq_iff hy hv).mpr (Ring.ordFrac_irreducible ha)
  have h2 : Y.variety.scheme.ord (q v) y = 1 := by
    apply (Y.variety.scheme.ord_eq_iff hz hv').mpr
    dsimp only [q, v]
    rw [functionFieldPullback_stalk]
    have h : Irreducible (Y.morphism.stalkMap y a) :=
      (MulEquiv.irreducible_iff (RingEquiv.ofBijective _ hb).toMulEquiv).mpr ha
    exact Ring.ordFrac_irreducible h
  let n := X.scheme.ord t (Y.morphism y)
  have h0 : X.scheme.ord (t / v ^ n) (Y.morphism y) = 0 := by
    rw [ord_div _ _ _ ht (zpow_ne_zero _ hv), ord_zpow _ _ hv, h1, mul_one, sub_self]
  obtain ⟨b, ⟨w, rfl⟩, hw⟩ := exists_stalk_unit_of_ord_eq_zero X.scheme _ hy _
    (div_ne_zero ht (zpow_ne_zero _ hv)) h0
  have h : Y.variety.scheme.ord (q (t / v ^ n)) y = 0 := by
    rw [← hw, show q = functionFieldPullback Y.morphism from rfl, functionFieldPullback_stalk]
    exact ord_eq_zero_of_stalk_unit _ _ hz (Units.map (Y.morphism.stalkMap y).hom.toMonoidHom w)
  rw [map_div₀, map_zpow₀, ord_div _ _ _ ht' (zpow_ne_zero _ hv'),
    ord_zpow _ _ hv', h2, mul_one] at h
  exact sub_eq_zero.mp h

#print axioms centre
#print axioms regular_centre
#print axioms ord_centre
end Q478.Discrepancy56

import TestDiscrepancy56Jump

/-! Index one on both sides of the discrepancy wall, proved on the stalk DVRs. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

variable {X Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]

/-- Integral covers are dominant without specifying this separately. -/
lemma dominant (p : Z ⟶ Y) [Etale p] : IsDominant p :=
  ⟨p.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩

variable [IsNoetherian Y] [IsNoetherian Z]
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (p : Z ⟶ Y) [IsFinite p] [Etale p]

include hY hZ in
/-- A uniformizer maps to a uniformizer, not just to a nonunit. -/
lemma uniformizer (F : PrimeDivisor Z) (a : Y.presheaf.stalk (p F.1)) (ha : Irreducible a) :
    Irreducible (p.stalkMap F.1 a) := by
  let R := Y.presheaf.stalk (p F.1)
  let S := Z.presheaf.stalk F.1
  let : Algebra R S := (p.stalkMap F.1).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (p.stalkMap F.1).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap p F.1
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap p F.1
  have : IsIntegrallyClosed R := hY _
  have : IsIntegrallyClosed S := hZ _
  have : IsDiscreteValuationRing R := dvr_stalk_of_normal_codimOne Y _ (down p F).2
  have : IsDiscreteValuationRing S := dvr_stalk_of_normal_codimOne Z _ F.2
  change Irreducible (algebraMap R S a)
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S),
      (IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp ha,
      Ideal.map_span, Set.image_singleton]

include hY hZ in
/-- Exact equality of the OAI orders on arbitrary nonzero rational functions. -/
theorem ord_etale [IsDominant p] (F : PrimeDivisor Z) (u : Y.functionField) (hu : u ≠ 0) :
    Z.ord (functionFieldPullback p u) F.1 = Y.ord u (p F.1) := by
  let E := down p F
  have : IsIntegrallyClosed (Y.presheaf.stalk (p F.1)) := hY _
  have : IsIntegrallyClosed (Z.presheaf.stalk F.1) := hZ _
  have : IsDiscreteValuationRing (Y.presheaf.stalk (p F.1)) :=
    dvr_stalk_of_normal_codimOne Y (p F.1) E.2
  have : IsDiscreteValuationRing (Z.presheaf.stalk F.1) := dvr_stalk_of_normal_codimOne Z _ F.2
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk (p F.1))
  let v := algebraMap (Y.presheaf.stalk (p F.1)) Y.functionField a
  have hv : v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha.ne_zero
  let q := functionFieldPullback p
  have hv' : q v ≠ 0 := (map_ne_zero_iff _ q.injective).mpr hv
  have hu' : q u ≠ 0 := (map_ne_zero_iff _ q.injective).mpr hu
  have h1 : Y.ord v (p F.1) = 1 :=
    (Y.ord_eq_iff (show Order.coheight (p F.1) = 1 from E.2) hv).mpr (Ring.ordFrac_irreducible ha)
  have h2 : Z.ord (q v) F.1 = 1 := by
    apply (Z.ord_eq_iff F.2 hv').mpr
    dsimp only [q, v]
    rw [functionFieldPullback_stalk]
    exact Ring.ordFrac_irreducible (uniformizer hY hZ p F a ha)
  let n := Y.ord u (p F.1)
  have h0 : Y.ord (u / v ^ n) (p F.1) = 0 := by
    rw [ord_div _ _ _ hu (zpow_ne_zero _ hv), ord_zpow _ _ hv, h1, mul_one, sub_self]
  obtain ⟨b, ⟨w, rfl⟩, hw⟩ := exists_stalk_unit_of_ord_eq_zero Y (p F.1) E.2 _
    (div_ne_zero hu (zpow_ne_zero _ hv)) h0
  have h : Z.ord (q (u / v ^ n)) F.1 = 0 := by
    rw [← hw, show q = functionFieldPullback p from rfl, functionFieldPullback_stalk]
    exact ord_eq_zero_of_stalk_unit Z _ F.2 (Units.map (p.stalkMap F.1).hom.toMonoidHom w)
  rw [map_div₀, map_zpow₀, ord_div _ _ _ hu' (zpow_ne_zero _ hv'),
    ord_zpow _ _ hv', h2, mul_one] at h
  exact sub_eq_zero.mp h

include hY hZ in
/-- Pullback of the actual point ideal, including its minimal order, commutes with the cover. -/
theorem ordersAt_etale [IsIntegral X] (f : Y ⟶ X) [IsDominant f] (x : X) (F : PrimeDivisor Z) :
    ordersAt (p ≫ f) x F = ordersAt f x (down p F) := by
  have := dominant p
  have h (s : Γ(X, ⊤)) (hs : s ≠ 0) :
      Z.ord (Z.germToFunctionField ⊤ ((p ≫ f).appTop s)) F.1 =
        Y.ord (Y.germToFunctionField ⊤ (f.appTop s)) (down p F).1 := by
    have he := functionFieldPullback_germ p ⊤ (f.appTop s)
    change _ = Z.germToFunctionField ⊤ ((p ≫ f).appTop s) at he
    rw [← he]
    exact ord_etale hY hZ p F _ ((map_ne_zero_iff _
      (Y.germToFunctionField_injective _)).mpr (pull_nonzero f s hs))
  ext n
  constructor
  · rintro ⟨s, hs, hx, rfl⟩
    exact ⟨s, hs, hx, (h s hs).symm⟩
  · rintro ⟨s, hs, hx, rfl⟩
    exact ⟨s, hs, hx, h s hs⟩

include hY hZ in
/-- Local equations give equality even if the divisor has a nontrivial Cartier index. -/
theorem qcoeff_etale [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (f : Y ⟶ X) [IsDominant f]
    (D : RationalWeilDivisor X) (hD : IsQCartier X D) (F : PrimeDivisor Z) :
    letI := dominant p
    pullbackQCartier hX (p ≫ f) D hD F = pullbackQCartier hX f D hD (down p F) := by
  have := dominant p
  obtain ⟨n, hn, h⟩ := hD
  obtain ⟨U, hU, u, hu⟩ := h (f (p F.1))
  rw [pullbackQCartier_apply_of_local hX (p ≫ f) D _ n hn U u hu F hU,
    pullbackQCartier_apply_of_local hX f D _ n hn U u hu (down p F) hU,
    functionFieldPullback_comp, RingHom.comp_apply,
    ord_etale hY hZ p F _ ((map_ne_zero_iff _ (functionFieldPullback f).injective).mpr u.ne_zero)]
  rfl

include hY hZ in
/-- The divisor used in `lift_kernel` really computes the round-up over the composite map. -/
theorem rounded_etale [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (f : Y ⟶ X) [IsDominant f]
    (D : RationalWeilDivisor X) (hD : IsQCartier X D) (KY M : WeilDivisor Y) (t : ℚ) :
    letI := dominant p
    rounded (rationalize Z (lift p KY) - pullbackQCartier hX (p ≫ f) D hD) (lift p M) t =
      lift p (rounded (rationalize Y KY - pullbackQCartier hX f D hD) M t) := by
  have := dominant p
  ext F
  simp only [lift_apply, rounded_apply, Finsupp.sub_apply, qcoeff_etale hY hZ p hX f D hD]
  rfl

#print axioms ord_etale
#print axioms ordersAt_etale
#print axioms rounded_etale
end Q478.Discrepancy56

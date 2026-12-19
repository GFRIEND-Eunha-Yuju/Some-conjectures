import TestPower60Layer
import TestPrincipal58Regular

/-! # A local equation for a single reduced prime and divisibility in the order sheaf

We keep the equation in the reduced ideal, not just its orders in the function
field. This gives the inclusion in the kernel of the actual restriction map. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.TheoremSeven.Cone55
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable (W : ComplexVariety) [Smooth W.structural] (hw : W.IsNormal)
    (D : WeilDivisor W.scheme) (E : PrimeDivisor W.scheme)

omit [Smooth W.structural] in
private lemma prime_colength (hc : (centre E.1).IsCartier) (F : PrimeDivisor W.scheme) :
    ((centre E.1).colength F.1).toNat = (Finsupp.single E (1 : ℤ)) F := by
  classical
  by_cases e : E = F
  · subst F
    rw [centre, colength_vanishingIdeal_closure]
    simp
  have ho : F.1 ∉ (centre E.1).support := by
    intro hF
    have gen : IsGenericPoint E.1 ((centre E.1).support : Set W.scheme) := by
      rw [centre, coe_support_vanishingIdeal]
      exact isGenericPoint_closure
    have le : F.1 ≤ E.1 := gen.specializes hF
    exact e (Subtype.ext ((show E.1 ⤳ F.1 from le).antisymm
      (((hc.maximal_iff hF).mpr F.2).2 gen.mem le)).eq)
  rw [colength_eq_zero.mpr ho]
  simp [e]

/-- A stalk generator in the reduced prime ideal with order one precisely at `E`. -/
theorem prime_generator (x : W.scheme) :
    ∃ r : W.scheme.Os x, (centre E.1).stalk x = Ideal.span {r} ∧
      ∃ g : W.scheme.functionField, g ≠ 0 ∧
        algebraMap (W.scheme.presheaf.stalk x) W.scheme.functionField r = g ∧
        ∀ᶠ y in 𝓝 x, ∀ F : PrimeDivisor W.scheme, F.1 = y →
          W.scheme.ord g F.1 = (Finsupp.single E (1 : ℤ)) F := by
  have hc : (centre E.1).IsCartier := prime_cartier (fun z ↦ by
    have := (W.structural.smoothAt z).isRegularLocalRing
    exact IsRegularLocalRing.uniqueFactorizationMonoid _) E
  obtain ⟨U,hx,t,ht,he⟩ := isCartier_iff.mp hc x
  let : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  let g := W.scheme.germToFunctionField U.1 t
  have hg : g ≠ 0 := (map_ne_zero_iff _ (W.scheme.germToFunctionField_injective _)).mpr
    (nonZeroDivisors.ne_zero ht)
  have eq (y : W.scheme) (hy : y ∈ U.1) :
      (centre E.1).stalk y = Ideal.span {W.scheme.germOs U.1 y hy t} := by
    rw [← map_germOs_ideal _ U y hy, he, Ideal.map_span, Set.image_singleton]
  refine ⟨_, eq x hx, g, hg, W.scheme.algebraMap_germ_eq_germToFunctionField hx t, ?_⟩
  filter_upwards [U.1.isOpen.mem_nhds hx] with y hy
  rintro F rfl
  let c := W.scheme.germOs U.1 F.1 hy t
  have eg : algebraMap (W.scheme.presheaf.stalk F.1) W.scheme.functionField c = g :=
    W.scheme.algebraMap_germ_eq_germToFunctionField hy t
  have hn : c ≠ 0 := fun hz ↦ hg (eg.symm.trans (by rw [hz, map_zero]))
  rw [← eg, ord_local W F.1 F.2 hn, ← prime_colength W E hc F, colength, eq F.1 hy]
  rfl

/-- Every section of `O(D-E)` is a multiple of a local equation of `E` in `O(D)`. -/
theorem prime_divisible (x : W.scheme)
    (a : divMod W hw (D - Finsupp.single E 1) x) :
    ∃ r ∈ (centre E.1).stalk x, ∃ b : divMod W hw D x,
      r • b = inc W hw D (D - Finsupp.single E 1) (drop_le D E) x a := by
  obtain ⟨r,hr,g,hg,eg,ho⟩ := prime_generator W E x
  let v : W.scheme.functionField := a.val
  have hb : v / g ∈ divSub W hw D x := by
    rw [mem_stalk_iff]
    filter_upwards [(mem_stalk_iff W hw (D - Finsupp.single E 1) x v).mp a.property, ho]
      with y ha hy
    by_cases h0 : v = 0
    · exact Or.inl (by rw [h0, zero_div])
    right
    intro F hF
    have h := ha.resolve_left h0 F hF
    rw [Finsupp.sub_apply] at h
    rw [ord_div _ _ _ h0 hg, hy F hF]
    omega
  refine ⟨r, hr.symm ▸ Ideal.subset_span (Set.mem_singleton r), ⟨_,hb⟩, Subtype.ext ?_⟩
  let t : W.scheme.presheaf.stalk x := r
  change t • (v / g) = v
  rw [Algebra.smul_def, show algebraMap _ W.scheme.functionField t = g from eg, mul_div_cancel₀ _ hg]

#print axioms prime_generator
#print axioms prime_divisible
end Q478.Power60

import TestThick60DoubleExact
import TestThick60Restriction
import TestPower60Stratum

/-! # The second prime in a simultaneous jump

In fact the first restriction is exact for *any* two different primes on the
smooth ambient variety. SNC will additionally make the scheme intersection
smooth and ensure transversality of all remaining labels. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Wall58 Q478.Principal58 Q478.Twist58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section Cartier
variable {X T : Scheme.{0}}

/-- A Cartier equation remains regular on an integral source not mapping
entirely into its zero locus. Use finite generation to propagate a putative
zero stalk to the generic point. -/
theorem cartier_on_integral [IsIntegral T] (i : T ⟶ X) {I : X.IdealSheafData}
    (hc : I.IsCartier) (t : T) (hg : IsGenericPoint t (univ : Set T)) (ht : i t ∉ I.support) :
    (I.comap i).IsCartier := by
  have fg := hc.fg.comap i
  refine ⟨fg,fun y ↦ ?_⟩
  obtain ⟨r,_,hr⟩ := hc.exists_stalk (i y)
  have e : (I.comap i).stalk y = Ideal.span {i.mapOs y r} := by
    rw [stalk_comap, hr, Ideal.map_span, image_singleton]
  refine ⟨_,mem_nonZeroDivisors_of_ne_zero ?_,e⟩
  intro hz
  have hbot : (I.comap i).stalk y = (⊥ : T.IdealSheafData).stalk y := by
    rw [e,Ideal.span_singleton_eq_bot.mpr hz,stalk_bot]
  obtain ⟨U,hU,hopen,hy⟩ := mem_nhds_iff.mp (fg.eventually_stalk_eq fg_bot hbot)
  have eq : (I.comap i).stalk t = (⊥ : T.IdealSheafData).stalk t :=
    hU ((hg.specializes (mem_univ y)).mem_open hopen hy)
  have htop : I.stalk (i t) = ⊤ := not_ne_iff.mp (mt I.mem_support_iff_stalk_ne_top.mpr ht)
  rw [stalk_bot,stalk_comap,htop,Ideal.map_top] at eq
  exact top_ne_bot eq

/-- The reduced prime is integral, and the other prime misses its generic point. -/
theorem cartier_on_other_prime [IsLocallyNoetherian X] (E F : PrimeDivisor X)
    (hne : E ≠ F) (i : T ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (hi : Set.range i = closure ({E.1} : Set X)) (hc : (centre F.1).IsCartier) :
    ((centre F.1).comap i).IsCartier := by
  obtain ⟨t,ht⟩ := hi.ge (subset_closure (mem_singleton E.1))
  have hg : IsGenericPoint t (univ : Set T) := by
    refine isGenericPoint_iff_specializes.mpr fun y ↦ iff_of_true ?_ (mem_univ _)
    apply i.isClosedEmbedding.isInducing.specializes_iff.mp
    rw [ht,specializes_iff_mem_closure,← hi]
    exact mem_range_self _
  have : IrreducibleSpace T := (irreducibleSpace_def T).mpr hg.isIrreducible
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced _
  refine cartier_on_integral i hc t hg ?_
  rw [ht]
  intro hE
  have gen : IsGenericPoint F.1 ((centre F.1).support : Set X) := by
    rw [centre, coe_support_vanishingIdeal]
    exact isGenericPoint_closure
  have le : E.1 ≤ F.1 := gen.specializes hE
  exact hne (Subtype.ext ((show F.1 ⤳ E.1 from le).antisymm
    (((hc.maximal_iff hE).mpr E.2).2 gen.mem le)).eq.symm)
end Cartier

variable (W : ComplexVariety) [Smooth W.structural] (hw : W.IsNormal)
    (R : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme)

/-- The actual inclusion of divisorial sheaves has coefficient ideal `I_F`. -/
theorem prime_labelMap : LabelMap (centre F.1)
    (inc W hw R (R - Finsupp.single F 1) (drop_le R F)) := by
  let J := centre F.1
  have : AlgebraicGeometry.IsReduced J.subscheme := by unfold J centre; infer_instance
  have hj : range J.subschemeι = closure ({F.1} : Set W.scheme) := by
    rw [range_subschemeι,show J = centre F.1 from rfl,centre,coe_support_vanishingIdeal]
    rfl
  refine LabelMap.of_range (line W hw _ (smooth_equation W _)) (line W hw _ (smooth_equation W _)) ?_
  intro x
  rw [← prime_restriction_ker W hw R F J.subschemeι hj,closed_unit_ker_stalk,ker_subschemeι]

/-- The one-step map after arbitrary base change. -/
theorem prime_stratum_map {T : Scheme.{0}} (i : T ⟶ W.scheme) :
    LabelMap ((centre F.1).comap i)
      (i.map𝒪.pullHom (inc W hw R (R - Finsupp.single F 1) (drop_le R F))) :=
  (prime_labelMap W hw R F).pull i

theorem prime_intersection_cartier (E : PrimeDivisor W.scheme) (hne : E ≠ F)
    {T : Scheme.{0}} (i : T ⟶ W.scheme) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced T]
    (hi : Set.range i = closure ({E.1} : Set W.scheme)) : ((centre F.1).comap i).IsCartier := by
  apply cartier_on_other_prime E F hne i hi
  exact prime_cartier (fun z ↦ by
    have := (W.structural.smoothAt z).isRegularLocalRing
    exact IsRegularLocalRing.uniqueFactorizationMonoid _) F

#print axioms cartier_on_integral
#print axioms cartier_on_other_prime
#print axioms prime_labelMap
#print axioms prime_stratum_map
#print axioms prime_intersection_cartier
end Q478.Power60

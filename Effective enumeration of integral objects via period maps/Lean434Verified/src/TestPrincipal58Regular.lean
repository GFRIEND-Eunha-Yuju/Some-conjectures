import TestPrincipal58Weil

/-! Remove the boundary altogether on a smooth complex variety. The reduced
closure of each prime divisor is an effective Cartier ideal: on an affine
chart its stalk is the localization of a height-one prime. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

section Prime
variable {X : Scheme.{0}}

private lemma closure_chart (U : X.affineOpens) {η : X} (hη : η ∈ U.1) :
    (centre η).ideal U = (U.2.primeIdealOf ⟨η,hη⟩).asIdeal := by
  let p := U.2.primeIdealOf ⟨η,hη⟩
  have ep : U.2.fromSpec p = η := U.2.fromSpec_primeIdealOf ⟨η,hη⟩
  have ec : U.2.fromSpec ⁻¹' closure ({η} : Set X) = closure {p} := by
    ext z
    change U.2.fromSpec z ∈ closure ({η} : Set X) ↔ z ∈ closure {p}
    rw [← specializes_iff_mem_closure, ← specializes_iff_mem_closure]
    exact (show η ⤳ U.2.fromSpec z ↔ U.2.fromSpec p ⤳ U.2.fromSpec z by rw [ep]).trans
      U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff
  rw [centre, vanishingIdeal_ideal]
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' closure ({η} : Set X)) = p.asIdeal
  rw [ec, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]

/-- The prime defining a divisor stays prime of height one at all of its
specializations, before imposing any factoriality hypothesis. -/
theorem prime_stalk (E : PrimeDivisor X) {x : X} (h : E.1 ⤳ x) :
    ((centre E.1).stalk x).IsPrime ∧ ((centre E.1).stalk x).height = 1 := by
  obtain ⟨U,hx,_⟩ := Scheme.IdealSheafData.exists_affine_nhds
    (show ∀ᶠ _ in 𝓝 x, True from Eventually.of_forall fun _ ↦ trivial)
  have he := h.mem_open U.1.isOpen hx
  let p := U.2.primeIdealOf ⟨E.1,he⟩
  let q := U.2.primeIdealOf ⟨x,hx⟩
  have ep : U.2.fromSpec p = E.1 := U.2.fromSpec_primeIdealOf ⟨E.1,he⟩
  have eq : U.2.fromSpec q = x := U.2.fromSpec_primeIdealOf ⟨x,hx⟩
  have hp : p.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight Γ(X, U.1) p, ← coheight_eq_of_isOpenImmersion U.2.fromSpec, ep]
    exact E.2
  have le : p ≤ q := (PrimeSpectrum.le_iff_specializes p q).mpr
    (U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by rw [ep, eq]; exact h))
  have hd : Disjoint (q.asIdeal.primeCompl : Set Γ(X, U.1)) (p.asIdeal : Set Γ(X, U.1)) :=
    Set.disjoint_left.mpr fun _ hq hmem ↦ hq (le hmem)
  let := (X.germOs U.1 x hx).toAlgebra
  have : IsLocalization q.asIdeal.primeCompl (X.Os x) := U.2.isLocalization_stalk ⟨x,hx⟩
  rw [← map_germOs_ideal _ U x hx, closure_chart U he]
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl (X.Os x)
    p.asIdeal p.isPrime hd,
    (IsLocalization.height_map_of_disjoint (S := X.Os x) q.asIdeal.primeCompl p.asIdeal hd).trans hp⟩

/-- An effective prime Cartier ideal, not only a locally principal support. -/
theorem prime_cartier [IsIntegral X] [IsLocallyNoetherian X]
    (h : ∀ x, UniqueFactorizationMonoid (X.Os x)) (E : PrimeDivisor X) :
    (centre E.1).IsCartier := by
  refine ⟨fg _,fun x ↦ ?_⟩
  change PrincipalCartier ((centre E.1).stalk x)
  by_cases hx : x ∈ (centre E.1).support
  · have sp : E.1 ⤳ x := by
      change x ∈ ((centre E.1).support : Set X) at hx
      rw [centre, coe_support_vanishingIdeal] at hx
      exact specializes_iff_mem_closure.mpr hx
    obtain ⟨hp,hh⟩ := prime_stalk E sp
    have := h x
    obtain ⟨a,ha⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
    refine ⟨a,mem_nonZeroDivisors_of_ne_zero ?_,ha⟩
    exact fun hz ↦ Ideal.ne_bot_of_height_eq_one hh (ha.trans (Ideal.span_singleton_eq_bot.mpr hz))
  · have ht := not_ne_iff.mp (mt (mem_support_iff_stalk_ne_top _).mpr hx)
    rw [ht]
    exact PrincipalCartier.top
end Prime

/-- No chosen boundary or exceptional-locus restriction: every Weil divisor
on a smooth complex variety has local equations. -/
theorem smooth_equation (V : ComplexVariety) [Smooth V.structural] (D : WeilDivisor V.scheme)
    (x : V.scheme) :
    ∃ U : V.scheme.Opens, x ∈ U ∧ ∃ f : V.scheme.functionFieldˣ,
      ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord (f : V.scheme.functionField) E.1 = D E := by
  let η : ↥D.support → V.scheme := fun i ↦ i.val.val
  let B : ↥D.support → V.scheme.IdealSheafData := fun i ↦ centre (η i)
  have ufd (z : V.scheme) : UniqueFactorizationMonoid (V.scheme.Os z) := by
    have := (V.structural.smoothAt z).isRegularLocalRing
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  have gen (i) : IsGenericPoint (η i) ((B i).support : Set V.scheme) := by
    unfold B centre
    rw [coe_support_vanishingIdeal]
    exact isGenericPoint_closure
  have h : CartierLabels B η := by
    refine ⟨fun i ↦ prime_cartier ufd i.val,?_,gen,fun _ _ e ↦ Subtype.ext (Subtype.ext e)⟩
    intro i
    unfold B centre
    infer_instance
  obtain ⟨U,hx,hU⟩ := labels_equations V h x
  refine ⟨U.1,hx,hU D fun E he ↦ Finsupp.notMem_support_iff.mp fun hm ↦ ?_⟩
  exact he ⟨E,hm⟩ (gen ⟨E,hm⟩).mem

#print axioms closure_chart
#print axioms prime_stalk
#print axioms prime_cartier
#print axioms smooth_equation
end Q478.Principal58

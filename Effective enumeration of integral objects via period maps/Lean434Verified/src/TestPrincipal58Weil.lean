import TestPrincipal58Log

/-! Local equations for arbitrary signed Weil divisors on the *given* log
boundary. A single neighbourhood works for every choice of coefficients. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

variable (V : ComplexVariety)

/-- Spread a stalk generator of an effective Cartier ideal to one rational
function, computing its orders on the whole neighbourhood by colength. -/
theorem cartier_equation {I : V.scheme.IdealSheafData} (h : I.IsCartier) (x : V.scheme) :
    ∃ f : V.scheme.functionFieldˣ, ∀ᶠ y in 𝓝 x, Order.coheight y = 1 →
      V.scheme.ord (f : V.scheme.functionField) y = ((I.colength y).toNat : ℤ) := by
  obtain ⟨a,ha,he⟩ := h.exists_stalk x
  obtain ⟨U,hx,t,ht⟩ := V.scheme.presheaf.exists_germ_eq (x := x) a
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  let b := V.scheme.germToFunctionField U t
  have hb : b ≠ 0 := by
    change V.scheme.germToFunctionField U t ≠ 0
    rw [← V.scheme.algebraMap_germ_eq_germToFunctionField hx t, ht]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero ha)
  have hs := (h.fg.fgAt x).eventually_eq
    (fgAt_span_singleton (V.scheme.regOn_rawOf U t x hx)) (by
      rw [V.scheme.rawOf_apply t hx, he]
      exact congrArg (fun u : V.scheme.Os x ↦ Ideal.span {u}) ht.symm)
  refine ⟨Units.mk0 b hb, ?_⟩
  filter_upwards [hs,U.isOpen.mem_nhds hx] with y hy hyU
  intro hcod
  let c := V.scheme.germOs U y hyU t
  have e : algebraMap (V.scheme.presheaf.stalk y) V.scheme.functionField c = b :=
    V.scheme.algebraMap_germ_eq_germToFunctionField hyU t
  have hc : c ≠ 0 := fun hz ↦ hb (e.symm.trans (by rw [hz, map_zero]))
  change V.scheme.ord b y = _
  rw [← e, ord_local V y hcod hc, colength, hy, V.scheme.rawOf_apply t hyU]
  rfl

variable {ι : Type*}

private lemma ord_units_prod (s : Finset ι) (f : ι → V.scheme.functionFieldˣ) (y : V.scheme) :
    V.scheme.ord (↑(∏ i ∈ s, f i) : V.scheme.functionField) y =
      ∑ i ∈ s, V.scheme.ord (f i : V.scheme.functionField) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Units.val_one]
    simpa using ord_zpow V.scheme 1 one_ne_zero 0 y
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Units.val_mul,
      V.scheme.ord_mul (f i).ne_zero (∏ j ∈ s, f j).ne_zero, ih]

variable [Finite ι] {B : ι → V.scheme.IdealSheafData}

/-- The neighbourhood is chosen *before* the divisor. In particular two
rounded walls on this boundary have equations on exactly the same chart. -/
theorem labels_equations {η : ι → V.scheme} (h : CartierLabels B η) (x : V.scheme) :
    ∃ U : V.scheme.affineOpens, x ∈ U.1 ∧ ∀ D : WeilDivisor V.scheme,
      (∀ E : PrimeDivisor V.scheme, (∀ i, E.1 ∉ (B i).support) → D E = 0) →
      ∃ f : V.scheme.functionFieldˣ, ∀ E : PrimeDivisor V.scheme, E.1 ∈ U.1 →
        V.scheme.ord (f : V.scheme.functionField) E.1 = D E := by
  classical
  let := Fintype.ofFinite ι
  choose g hg using fun i ↦ cartier_equation V (h.cartier i) x
  obtain ⟨U,hx,hu⟩ := Scheme.IdealSheafData.exists_affine_nhds (Filter.eventually_all.mpr hg)
  let e : ι → PrimeDivisor V.scheme := fun i ↦ ⟨η i, h.coheight i⟩
  refine ⟨U,hx,fun D off ↦ ⟨∏ i, g i ^ D (e i), fun E hE ↦ ?_⟩⟩
  rw [ord_units_prod]
  simp only [Units.val_zpow_eq_zpow_val, ord_zpow V.scheme _ (Units.ne_zero _),
    fun i ↦ hu E.1 hE i E.2]
  by_cases hm : ∀ i, E.1 ∉ (B i).support
  · rw [off E hm]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [colength_eq_zero.mpr (hm i)]; simp
  · push Not at hm
    obtain ⟨j,hj⟩ := hm
    have ej : E = e j := Subtype.ext (h.eq_of_mem E.2 hj)
    rw [ej, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [e, h.colength]
    · intro i _ hij
      simp [e, h.colength, hij]

/-- Local equation in the function field for a Weil divisor supported on
an irreducibly labelled finite SNC boundary, including negative coefficients. -/
theorem snc_equation (D : WeilDivisor V.scheme) (snc : V.structural.SNC B)
    (ir : ∀ i, IsIrreducible ((B i).support : Set V.scheme))
    (off : ∀ E : PrimeDivisor V.scheme, (∀ i, E.1 ∉ (B i).support) → D E = 0)
    (x : V.scheme) :
    ∃ U : V.scheme.Opens, x ∈ U ∧ ∃ f : V.scheme.functionFieldˣ,
      ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord (f : V.scheme.functionField) E.1 = D E := by
  obtain ⟨U,hx,hU⟩ := labels_equations V (snc.cartierLabels ir) x
  exact ⟨U.1,hx,hU D off⟩

#print axioms cartier_equation
#print axioms ord_units_prod
#print axioms labels_equations
#print axioms snc_equation
end Q478.Principal58

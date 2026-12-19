import SevenExplicit

/-! # Theorem 7.1: the bicanonical order on a possibly singular model

A prime over the complex quotient need not be presented on a smooth model.
We work at the original prime, assume normality only there, and transport the
coefficient computed on a smooth open back to the original model's function
field. The order in the conclusion is taken in the original height-one DVR.
-/
noncomputable section
namespace Q478.TheoremSeven
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre (D)
open Divisorial CanonicalPullback
open scoped nonZeroDivisors
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

private theorem dvr_of_dim_one {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] (hn : IsIntegrallyClosed R) (hd : ringKrullDim R = 1) :
    IsDiscreteValuationRing R := by
  have he : ¬IsField R := fun h => zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd)
  have hl : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simpa using hd.le)
  apply ((IsDiscreteValuationRing.TFAE R he).out 4 1).mp
  refine ⟨hn, IsLocalRing.maximalIdeal R,
    ⟨IsLocalRing.isField_iff_maximalIdeal_eq.not.mp he, inferInstance⟩, ?_⟩
  exact fun I hi => IsLocalRing.eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.mp hl I hi.1 hi.2)

/-- An isomorphism of DVRs preserves the normalized order, including on fractions. -/
private theorem order_map {R S K L : Type} [CommRing R] [CommRing S]
    [IsDomain R] [domS : IsDomain S] [IsDiscreteValuationRing R] [dvS : IsDiscreteValuationRing S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) (x : K) :
    Ring.ordFrac S (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) e x) = Ring.ordFrac R x := by
  have aux (a : R) : Ring.ordFrac S (algebraMap S L (e a)) = Ring.ordFrac R (algebraMap R K a) := by
    by_cases ha : a = 0
    · simp [ha]
    have he := (map_ne_zero_iff _ e.injective).mpr ha
    have ho : Ring.ord S (e a) = Ring.ord R a := by
      obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible R
      obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hb
      have hc := hb.map e
      rw [map_mul, map_pow, Ring.ord_mul' _ (mem_nonZeroDivisors_of_ne_zero (u.isUnit.map e).ne_zero),
        Ring.ord_mul' _ (mem_nonZeroDivisors_of_ne_zero u.ne_zero),
        Ring.ord_of_isUnit (u.isUnit.map e), Ring.ord_of_isUnit u.isUnit,
        Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hc.ne_zero),
        Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hb.ne_zero),
        Ring.ord_of_irreducible hc, Ring.ord_of_irreducible hb]
    have h := (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))).symm
    rw [Ring.ordFrac_eq_ord S he, Ring.ordFrac_eq_ord R ha,
      Ring.ordMonoidWithZeroHom_eq_coe S (mem_nonZeroDivisors_of_ne_zero he) (ho.trans h),
      Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_of_ne_zero ha) h]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_div₀, map_div₀, aux, aux]

variable {W : Scheme.{0}} [IsIntegral W] (p : W ⟶ Sp D)

/-- The restriction map at the given point, not an abstract DVR identification. -/
def openStalk {V : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i] (w : V) :
    W.Os (i w) ≃+* V.Os w :=
  RingEquiv.ofBijective (i.mapOs w) (ConcreteCategory.bijective_of_isIso (i.stalkMap w))

open private ft_X from ConeBirational

theorem normal_prime_dvr [LocallyOfFiniteType p] (z : W) (hz : Order.coheight z = 1)
    (hn : IsIntegrallyClosed (W.Os z)) : IsDiscreteValuationRing (W.Os z) := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ πX)
  apply dvr_of_dim_one hn
  exact (ringKrullDim_stalk_eq_coheight z).trans (by simp [hz])

/-- On every integral birational model locally of finite type, each prime normal
at its generic point belongs to a smooth neighbourhood. On *every* such open,
for *every* local generator of the reflexive square at the centre, the resulting
coefficient in `W.Fn` has order at least `-2` in the DVR of `W` itself. -/
theorem normal_model_log_canonical [LocallyOfFiniteType p]
    (hb : Scheme.BirationalOver p (𝟙 (Sp D))) (z : W) (hz : Order.coheight z = 1)
    (hn : IsIntegrallyClosed (W.Os z)) :
    (∃ U : W.Opens, z ∈ U ∧ Smooth ((U.ι ≫ p) ≫ πX)) ∧
    ∀ (U : W.Opens) (hu : z ∈ U) (_ : Smooth ((U.ι ≫ p) ≫ πX)),
      let w : U.toScheme := ⟨z,hu⟩
      ∃ (h : SmoothN ((U.ι ≫ p) ≫ πX) 3) (hw : Order.coheight w = 1),
        Scheme.BirationalOver (U.ι ≫ p) (𝟙 (Sp D)) ∧
        ∀ (L : Type) [Field L] [Algebra (U.toScheme.Os w) L] [IsFractionRing (U.toScheme.Os w) L]
          (α : SquareStalk (p z)), Submodule.span ((Sp D).Os (p z)) {α} = ⊤ →
          letI := normal_prime_dvr p z hz hn
          let ϕ : L ≃+* W.Fn := IsFractionRing.ringEquivOfRingEquiv (openStalk U.ι w).symm
          let a := localPull (U.ι ≫ p) h w L α
          let v := Ring.ordFrac (W.Os z) (ϕ a)
          v = stalkOrder (U.ι ≫ p) h w hw a ∧ v ≠ 0 ∧ -2 ≤ v.log ∧
            1 + (v.log : ℚ) / 2 = logDiscrepancy (U.ι ≫ p) h w ∧
            0 ≤ 1 + (v.log : ℚ) / 2 := by
  have := ft_X
  have hd := normal_prime_dvr p z hz hn
  constructor
  · have : LocallyOfFinitePresentation (p ≫ πX) :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have hs : (p ≫ πX).SmoothAt z := Scheme.Hom.smoothAt_iff_regular.mpr inferInstance
    refine ⟨(p ≫ πX).smoothLocus, Scheme.Hom.mem_smoothLocus.mpr hs.formal, ?_⟩
    rw [Category.assoc, ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq (p ≫ πX).smoothLocus.ι (p ≫ πX)]
    exact top_unique fun x _ => x.property
  intro U hu hs
  let w : U.toScheme := ⟨z,hu⟩
  have hb' := (U.birationalOver_of_dense p (U.isOpen.dense ⟨z,hu⟩)).trans hb
  have h := Singularity.model_threefold (U.ι ≫ p) hb'
  have hw : Order.coheight w = 1 := by
    have e := (openStalk U.ι w).ringKrullDim
    have e' := (ringKrullDim_stalk_eq_coheight w).symm.trans
      (e.symm.trans (ringKrullDim_stalk_eq_coheight z))
    exact (WithBot.coe_injective e').trans hz
  refine ⟨h, hw, hb', ?_⟩
  intro L _ _ _ α hα
  have := (((U.ι ≫ p) ≫ πX).smoothAt w).isDomain
  have := (((U.ι ≫ p) ≫ πX).smoothAt w).isRegularLocalRing
  have : IsDiscreteValuationRing (U.toScheme.Os w) := by
    apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
    rw [Scheme.coheight_of_regular] at hw
    exact_mod_cast hw
  have he := order_map (S := W.Os z) (L := W.Fn) (domS := W.instIsDomainOsOfIsIntegral z)
    (dvS := hd) (openStalk U.ι w).symm (localPull (U.ι ≫ p) h w L α)
  obtain ⟨hne,heq,hle,_⟩ := lc_local (U.ι ≫ p) h hb' w hw L α hα
  have transfer {a b : WithZero (Multiplicative ℤ)} {d : ℚ} (e : a = b) (nb : b ≠ 0)
      (lb : -2 ≤ b.log) (ed : (b.log : ℚ) / 2 = d - 1) :
      a ≠ 0 ∧ -2 ≤ a.log ∧ 1 + (a.log : ℚ) / 2 = d ∧ 0 ≤ 1 + (a.log : ℚ) / 2 := by
    subst a
    have lq : (-2 : ℚ) ≤ (b.log : ℚ) := by exact_mod_cast lb
    exact ⟨nb, lb, by linarith, by linarith⟩
  exact ⟨he, transfer he hne hle heq⟩

#print axioms normal_model_log_canonical
end Q478.TheoremSeven
end

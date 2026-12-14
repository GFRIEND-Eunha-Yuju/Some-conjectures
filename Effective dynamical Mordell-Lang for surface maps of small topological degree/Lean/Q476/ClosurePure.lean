import Mathlib

/-!
# Pure dimension of a principal section of an affine domain

Noether normalization contracts a nonzero prime of height at most one
to a height-one prime of a polynomial ring. Omitting a variable of its
generator gives independent coordinates on the section.
-/

namespace Q476.Algo.Closure

open MvPolynomial

universe u

variable {K : Type u} [Field K]

private theorem trdeg_quotient_upper {n : ℕ}
    (p : Ideal (MvPolynomial (Fin (n + 1)) K)) [p.IsPrime] (hne : p ≠ ⊥) :
    Algebra.trdeg K (MvPolynomial (Fin (n + 1)) K ⧸ p) ≤ n := by
  let x := fun i : Fin (n + 1) => Ideal.Quotient.mkₐ K p (X i)
  have he : MvPolynomial.aeval x = Ideal.Quotient.mkₐ K p := by
    ext i
    rw [aeval_X]
  have hadj : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, he]
    exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective K p)
  have hint : Algebra.IsIntegral (Algebra.adjoin K (Set.range x))
      (MvPolynomial (Fin (n + 1)) K ⧸ p) := by
    rw [hadj]
    apply Algebra.isIntegral_def.mpr
    intro b
    exact isIntegral_algebraMap (x := (⟨b, by simp⟩ :
      (⊤ : Subalgebra K (MvPolynomial (Fin (n + 1)) K ⧸ p))))
  have hfaith : FaithfulSMul K (MvPolynomial (Fin (n + 1)) K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (MvPolynomial (Fin (n + 1)) K ⧸ p)).injective
  have alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x))
      (MvPolynomial (Fin (n + 1)) K ⧸ p) :=
    ⟨fun b => (Algebra.isIntegral_def.mp hint b).isAlgebraic⟩
  apply Cardinal.lt_natCast_add_one_iff.mp
  by_contra! h
  have hb : IsTranscendenceBasis K x := by
    exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x
      (by simpa using h)
  have hinj := algebraicIndependent_iff_injective_aeval.mp hb.1
  rw [he] at hinj
  obtain ⟨g, hg, hg0⟩ := p.ne_bot_iff.mp hne
  apply hg0
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hg

private theorem trdeg_quotient_lower {n : ℕ}
    (p : Ideal (MvPolynomial (Fin (n + 1)) K)) [p.IsPrime] (hne : p ≠ ⊥)
    (hp : p.IsPrincipal) :
    (n : Cardinal.{u}) ≤ Algebra.trdeg K (MvPolynomial (Fin (n + 1)) K ⧸ p) := by
  obtain ⟨g, hg⟩ := hp
  change p = Ideal.span {g} at hg
  have hg0 : g ≠ 0 := by
    intro hz
    exact hne (by rw [hg, hz]; simp)
  have hvars : g.vars.Nonempty := by
    by_contra hv
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hv)
    have hcoeff : g.coeff 0 ≠ 0 := by
      intro hz
      apply hg0
      exact hc.trans (by rw [hz, map_zero])
    have hmem : g ∈ p := hg.symm ▸ Ideal.mem_span_singleton_self g
    apply Ideal.IsPrime.ne_top' (I := p)
    exact p.eq_top_of_isUnit_mem hmem (hc.symm ▸ hcoeff.isUnit.map C)
  obtain ⟨i, hi⟩ := hvars
  let e := (Ideal.Quotient.mkₐ K p).comp
    (rename i.succAbove : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K)
  have hinj : Function.Injective e := by
    intro a b hab
    have hm : rename i.succAbove (a - b) ∈ p := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hab
    rw [hg, Ideal.mem_span_singleton] at hm
    obtain ⟨z, hz⟩ := hm
    by_cases hzero : z = 0
    · apply sub_eq_zero.mp
      apply rename_injective i.succAbove Fin.succAbove_right_injective
      rw [hz, hzero, mul_zero, map_zero]
    have hv : i ∈ (rename i.succAbove (a - b)).vars := by
      rw [hz, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hg0 hzero]
      exact (Nat.add_pos_left (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)) _).ne'
    obtain ⟨j, _, hj⟩ := mem_vars_rename i.succAbove (a - b) hv
    exact False.elim (Fin.succAbove_ne i j hj)
  simpa using trdeg_le_of_injective e hinj

private theorem trdeg_integral_extension (K S A : Type u) [Field K]
    [CommRing S] [IsDomain S] [CommRing A] [IsDomain A]
    [Algebra K S] [Algebra K A] [Algebra S A] [IsScalarTower K S A]
    [FaithfulSMul S A] [Algebra.IsIntegral S A] :
    Algebra.trdeg K A = Algebra.trdeg K S := by
  have hz : Algebra.trdeg S A = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq (A := A) K S, hz, add_zero]

private theorem trdeg_normalized_quotient {n : ℕ} {A : Type u}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra K A]
    [Algebra (MvPolynomial (Fin (n + 1)) K) A]
    [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) A]
    [FaithfulSMul (MvPolynomial (Fin (n + 1)) K) A]
    [Algebra.IsIntegral (MvPolynomial (Fin (n + 1)) K) A]
    (q : Ideal A) [q.IsPrime] (hne : q ≠ ⊥) (hq : q.height ≤ 1) :
    Algebra.trdeg K (A ⧸ q) = n := by
  let p := q.under (MvPolynomial (Fin (n + 1)) K)
  have hne' : p ≠ ⊥ := Ideal.under_ne_bot _ hne
  have hheight : p.height = 1 := by
    apply le_antisymm
    · rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q] at hq
      exact le_trans le_self_add hq
    · simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne')
  have hprincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hheight
  rw [trdeg_integral_extension K (MvPolynomial (Fin (n + 1)) K ⧸ p) (A ⧸ q)]
  exact le_antisymm (trdeg_quotient_upper p hne') (trdeg_quotient_lower p hne' hprincipal)

/-- A nonzero prime of height at most one in an affine domain of
transcendence degree n+1 has quotient of transcendence degree n. -/
theorem trdeg_height_one {n : ℕ} {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra K A] [Algebra.FiniteType K A]
    (ht : Algebra.trdeg K A = ↑(n + 1 : ℕ))
    (q : Ideal A) [q.IsPrime] (hne : q ≠ ⊥) (hq : q.height ≤ 1) :
    Algebra.trdeg K (A ⧸ q) = n := by
  obtain ⟨s, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg K A
  have hs : s = n + 1 := by
    letI : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
    haveI : Module.Finite (MvPolynomial (Fin s) K) A := hfinite
    haveI : FaithfulSMul (MvPolynomial (Fin s) K) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
    haveI : IsScalarTower K (MvPolynomial (Fin s) K) A :=
      IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
    rw [trdeg_integral_extension K (MvPolynomial (Fin s) K) A,
      MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at ht
    exact_mod_cast ht
  subst s
  letI : Algebra (MvPolynomial (Fin (n + 1)) K) A := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin (n + 1)) K) A := hfinite
  haveI : FaithfulSMul (MvPolynomial (Fin (n + 1)) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  haveI : IsScalarTower K (MvPolynomial (Fin (n + 1)) K) A :=
    IsScalarTower.of_algebraMap_eq fun k => (g.commutes k).symm
  exact trdeg_normalized_quotient (K := K) (n := n) q hne hq

set_option backward.isDefEq.respectTransparency false in
/-- Every irreducible component of a proper principal cut of a
three-dimensional irreducible affine variety has dimension two. -/
theorem trdeg_minimal_hypersurface {d : ℕ} {I J : Ideal (MvPolynomial (Fin d) K)}
    [I.IsPrime] (hI : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 3)
    {f : MvPolynomial (Fin d) K} (hf : f ∉ I)
    (hJ : J ∈ (I ⊔ Ideal.span {f}).minimalPrimes) :
    Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = 2 := by
  have hIJ : I ≤ J := le_sup_left.trans hJ.le
  haveI : J.IsPrime := hJ.isPrime
  haveI : (J.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (I.mk_ker.trans_le hIJ)
  have hne : J.map (Ideal.Quotient.mk I) ≠ ⊥ := by
    intro hz
    have hfJ : f ∈ J := (le_sup_right.trans hJ.le) (Ideal.mem_span_singleton_self f)
    have hm := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hfJ
    rw [hz, Ideal.mem_bot] at hm
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  have ht := trdeg_height_one (K := K) (n := 2) (by simpa using hI)
    (J.map (Ideal.Quotient.mk I)) hne (Ideal.map_height_le_one_of_mem_minimalPrimes hJ)
  have he : Algebra.trdeg K
      ((MvPolynomial (Fin d) K ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) =
      Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) := by
    apply AlgEquiv.trdeg_eq
    exact DoubleQuot.quotQuotEquivQuotOfLEₐ K hIJ
  exact he.symm.trans (by simpa using ht)

end Q476.Algo.Closure

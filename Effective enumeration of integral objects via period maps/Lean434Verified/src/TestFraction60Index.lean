import TestFraction60Free

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {V : ComplexVariety}

private theorem coeff_bound (T : WeilDivisor V.scheme) : ∃ N : ℕ, ∀ E, T E ≤ (N : ℤ) := by
  classical
  obtain ⟨z,hz⟩ := (T.support.finite_toSet.image (fun E ↦ T E)).bddAbove
  refine ⟨z.toNat,fun E ↦ ?_⟩
  by_cases he : T E = 0
  · rw [he]; exact Int.natCast_nonneg _
  exact (hz ⟨E,Finsupp.mem_support_iff.mpr he,rfl⟩).trans (by omega)

/-- Remove the finitely many remaining poles by one power of a global
section cutting out the complement. The resulting section is still a frame
at *every* point of the original basic open. -/
theorem extend_basic (hn : V.IsNormal) (T : WeilDivisor V.scheme)
    (g : Γ(V.scheme, ⊤)) (hg : g ≠ 0) (v : V.scheme.functionFieldˣ)
    (eq : ∀ E : PrimeDivisor V.scheme, E.1 ∈ V.scheme.basicOpen g →
      V.scheme.ord v.val E.1 = T E) :
    ∃ w : V.scheme.functionFieldˣ, (∀ E : PrimeDivisor V.scheme, 0 ≤ V.scheme.ord w.val E.1 + (-T) E) ∧
      ∀ E : PrimeDivisor V.scheme, E.1 ∈ V.scheme.basicOpen g →
        V.scheme.ord w.val E.1 + (-T) E = 0 := by
  let a := V.scheme.germToFunctionField ⊤ g
  have ha : a ≠ 0 := (map_ne_zero_iff _ (V.scheme.germToFunctionField_injective _)).mpr hg
  obtain ⟨N,hN⟩ := coeff_bound (V := V) (T - principalDivisor V.scheme v)
  let w := v * (Units.mk0 a ha)^N
  have val (E : PrimeDivisor V.scheme) : V.scheme.ord w.val E.1 =
      V.scheme.ord v.val E.1 + (N : ℤ) * V.scheme.ord a E.1 := by
    dsimp only [w]
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact (V.scheme.ord_mul v.ne_zero (pow_ne_zero N ha)).trans
      (congrArg (V.scheme.ord v.val E.1 + ·) (ord_pow V.scheme a ha N E.1))
  have loc (E : PrimeDivisor V.scheme) (he : E.1 ∈ V.scheme.basicOpen g) :
      V.scheme.ord w.val E.1 + (-T) E = 0 := by
    have h0 : V.scheme.ord a E.1 = 0 := (ord_eq_zero_iff_basicOpen hn g hg E).mpr he
    rw [val,eq E he,h0,mul_zero,add_zero,Finsupp.neg_apply,add_neg_cancel]
  refine ⟨w,fun E ↦ ?_,loc⟩
  by_cases he : E.1 ∈ V.scheme.basicOpen g
  · exact (loc E he).ge
  have h0 : V.scheme.ord a E.1 ≠ 0 := mt (ord_eq_zero_iff_basicOpen hn g hg E).mp he
  have h1 : 0 ≤ V.scheme.ord a E.1 := ord_nonneg_of_section V.scheme ⊤ g hg E.1 trivial
  have hn' := hN E
  rw [Finsupp.sub_apply,principalDivisor_apply] at hn'
  have hb : (N : ℤ) ≤ (N : ℤ) * V.scheme.ord a E.1 :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  rw [val,Finsupp.neg_apply]
  omega

variable {X : ComplexVariety} (hX : X.IsNormal) (f : V.scheme ⟶ X.scheme) [IsDominant f]
    {P : RationalWeilDivisor X.scheme} (hQ : IsQCartier X.scheme P)

/-- Integral multiple at exactly the index of the supplied Q-Cartier presentation. -/
def indexedPull : WeilDivisor V.scheme :=
  (pullbackQCartier hX f P hQ).mapRange (fun q ↦ ⌊(hQ.data.index : ℚ) * q⌋) (by simp)

lemma index_local (z : X.scheme) (E : PrimeDivisor V.scheme) (he : f E.1 ∈ hQ.data.chart z) :
    (hQ.data.index : ℚ) * pullbackQCartier hX f P hQ E =
      (V.scheme.ord (functionFieldPullback f (hQ.data.equation z).val) E.1 : ℚ) := by
  rw [pullbackQCartier_apply_of_local hX f P hQ _ hQ.data.index_pos _ _ (hQ.data.ord_eq z) E he,
    mul_div_cancel₀ _ (by exact_mod_cast hQ.data.index_pos.ne')]

theorem indexedPull_apply (E : PrimeDivisor V.scheme) :
    (indexedPull hX f hQ E : ℚ) = (hQ.data.index : ℚ) * pullbackQCartier hX f P hQ E := by
  rw [indexedPull,Finsupp.mapRange_apply,index_local hX f hQ _ E (hQ.data.mem_chart _),Int.floor_intCast]

/-- Over an affine base, the negative indexed pullback has enough *global*
rational sections. This is not the assertion that the pullback is principal. -/
theorem free_index [IsAffine X.scheme] (hn : V.IsNormal) : FreeDiv V (-indexedPull hX f hQ) := by
  intro y
  obtain ⟨s,hs,hy⟩ := (isAffineOpen_top X.scheme).exists_basicOpen_le
    (V := hQ.data.chart (f y)) ⟨f y,hQ.data.mem_chart _⟩ trivial
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [X.scheme.basicOpen_zero] at hy
    exact hy
  refine ⟨V.scheme.basicOpen (f.appTop s),by rw [← Scheme.preimage_basicOpen_top]; exact hy,?_⟩
  apply extend_basic hn _ _ (pull_nonzero f s hs0)
    (Units.map (functionFieldPullback f).toMonoidHom (hQ.data.equation (f y)))
  intro E he
  rw [← Scheme.preimage_basicOpen_top] at he
  apply Int.cast_injective (α := ℚ)
  exact (indexedPull_apply hX f hQ E |>.trans (index_local hX f hQ (f y) E (hs he))).symm


#print axioms extend_basic
#print axioms indexedPull_apply
#print axioms free_index
end Q478.Fraction60

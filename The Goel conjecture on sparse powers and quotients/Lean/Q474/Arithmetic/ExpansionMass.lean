import Q474.Arithmetic.ExpansionSupport

namespace Q474.Arithmetic
open Q474.Geometry Q474.Counter OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
noncomputable section
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {n : ℕ}
  [NumberField K] [NumberField L]
local notation "A" => AddMonoidAlgebra K (Option ι → ℤ)

set_option maxHeartbeats 1600000 in
theorem expansion_mass (e : K ≃+* L) (g : ι → K) (hg : ∀ j, g j ≠ 0)
    {m : ℕ} (hm : 0 < m) (v : FinPlace L)
    (p : Fin n → A) (d : Fin n → ℕ) (b : Option ι → ℤ) (c : K) (hc : c ≠ 0)
    (x : A) (hx : x = AddMonoidAlgebra.single b c * ∏ i, p i ^ d i)
    (u : Option ι → ℤ) (hu : u ∈ x.coeff.support)
    (hval : v.valuation L (e (torusEvaluation (orbitTuple g hg m) x)) ≤ 1)
    (z : Fin n → L) (hz : ∀ i, z i ≠ 0)
    (he : ∀ i, z i = e (torusEvaluation (orbitTuple g hg m) (p i))) :
    (m : ℝ) * ((Place.fin v).weight * Real.log (v.abv (e (∏ j, g j ^ u (some j))))) ≤
      (∑ i, (d i : ℝ) * mass (fun w : ↥(p i).coeff.support =>
        expansionTerm e g m w.val) (z i) (.fin v)) +
        height (e c) + (u none).natAbs * Real.log m := by
  let y := fun i => fun w : ↥(p i).coeff.support => expansionTerm e g m w.val
  let f := fun w => Real.log (v.abv (expansionTerm e g m w))
  have hn (w : Option ι → ℤ) := (v.abv.pos (expansionTerm_ne e g hg hm w)).ne'
  have hf (a b : Option ι → ℤ) : f (a + b) = f a + f b := by
    unfold f
    rw [expansionTerm_add e g hg hm,map_mul,Real.log_mul (hn _) (hn _)]
  have hw (i : Fin n) (a : Option ι → ℤ) (ha : a ∈ (p i).coeff.support) :
      f a ≤ Real.log ((Place.fin v).abvMax (y i)) :=
    Real.log_le_log (v.abv.pos (expansionTerm_ne e g hg hm a))
      ((Place.fin v).le_abvMax (Set.finite_range (y i)) ⟨a,ha⟩)
  have hu' := hu
  rw [hx] at hu'
  obtain ⟨b',hb',a,ha,hu''⟩ := support_decompose _ _ hu'
  have heq : b = b' := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hb'
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right h]
  subst b'
  have hprod := product_mass_comparison (Place.fin v) (fun i => ↥(p i).coeff.support)
    y z hz d _ (expansion_support f hf p _ hw Finset.univ d a ha)
  have hcz : e c ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hc
  have hzprod : (∏ i, z i ^ d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)
  rw [hx,map_mul,map_mul,expansionTerm_single e g hg hm,map_prod,map_prod] at hval
  simp only [map_pow,← he] at hval
  have hab := (v.abv_le_one_iff _).mpr hval
  have hlog := Real.log_nonpos (v.abv.nonneg _) hab
  rw [map_mul,Real.log_mul (v.abv.pos (mul_ne_zero hcz (expansionTerm_ne e g hg hm b))).ne'
    (v.abv.pos hzprod).ne',map_mul,Real.log_mul (v.abv.pos hcz).ne' (hn b)] at hlog
  have ht : (m : L) ^ u none ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  have ht' := negative_log_le_height v _ ht
  have htime : height ((m : L) ^ u none) = (u none).natAbs * Real.log m := by
    cases u none with
    | ofNat k => simp only [Int.ofNat_eq_natCast,zpow_natCast,Int.natAbs_natCast,
        height_pow,time_height m hm]
    | negSucc k => simp only [zpow_negSucc,height_inv,height_pow,time_height m hm,Int.natAbs_negSucc]
  rw [htime] at ht'
  have hr : e (∏ j, g j ^ u (some j)) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j))
  have hfu : Real.log (v.abv ((m : L) ^ u none)) +
      (m : ℝ) * Real.log (v.abv (e (∏ j, g j ^ u (some j)))) = f b + f a := by
    rw [← hf,← hu'']
    unfold f expansionTerm
    rw [map_mul,Real.log_mul (v.abv.pos ht).ne' (v.abv.pos (pow_ne_zero m hr)).ne',
      map_pow,Real.log_pow]
  change Real.log (v.abv (e c)) + f b + Real.log (v.abv (∏ i, z i ^ d i)) ≤ 0 at hlog
  rw [Place.abv_fin] at hprod
  have hwl := mul_le_mul_of_nonneg_left hlog (Place.fin v).weight_pos.le
  have hwe := congrArg (fun t : ℝ => (Place.fin v).weight * t) hfu
  change _ ≤ (∑ i, (d i : ℝ) * mass (y i) (z i) (.fin v)) + _ + _
  linarith only [hprod,hwl,hwe,ht',negative_log_le_height v _ hcz]

end
end Q474.Arithmetic

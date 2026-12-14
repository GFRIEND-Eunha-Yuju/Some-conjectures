import Q474.Counter.ExpandingPrimes
import Q474.Counter.ExpansionFactors

/-! Restore every omitted factor and obtain a bound for the original S. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Arithmetic
open scoped NumberField Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem negative_log_le_height (w : FinPlace K) (x : K) (hx : x ≠ 0) :
    (Place.fin w).weight * (-Real.log (w.abv x)) ≤ height x := by
  let y := fun _ : Unit => x⁻¹
  let z := fun o : Option Unit => o.elim 1 y
  have hf : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abvMax z)) :=
    (Place.hasFiniteSupport_log_abvMax (Set.finite_range z)).mul_right (fun v => v.weight)
  have hn (v : Place K) : 0 ≤ v.weight * Real.log (v.abvMax z) :=
    mul_nonneg v.weight_pos.le (Real.log_nonneg (v.one_le_abvMax_elim (Set.finite_range y)))
  have h := partial_finsum _ hf hn id Function.injective_id {Place.fin w}
  rw [Finset.sum_singleton, id_eq] at h
  have h' : (Place.fin w).weight * Real.log ((Place.fin w).abvMax z) ≤ height (x⁻¹) := by
    apply h.trans_eq
    change _ = projectiveHeight z
    rw [projectiveHeight_eq (Set.finite_range z)]
    exact (Place.logHeight_eq z (Set.finite_range z)).symm
  rw [height_inv] at h'
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ (Place.fin w).weight_pos.le
  have he := (Place.fin w).le_abvMax (Set.finite_range z) (some ())
  change w.abv (x⁻¹) ≤ _ at he
  rw [← Real.log_inv, ← map_inv₀]
  exact Real.log_le_log (w.abv.pos (inv_ne_zero hx)) he

theorem single_product_mass (χ : Λ →* K) (w : FinPlace K) (a b : Λ)
    (c : Polynomial K) (P : R) (m : ℕ)
    (hn : recurrenceEval χ m (MonoidAlgebra.single a c * P) ≠ 0) :
    (Place.fin w).weight * (Real.log (w.abv (χ (a * b))) * m -
      Real.log (w.abv (recurrenceEval χ m (MonoidAlgebra.single a c * P)))) ≤
    (Place.fin w).weight * (Real.log (w.abv (χ b)) * m -
      Real.log (w.abv (recurrenceEval χ m P))) + height (c.eval (m : K)) := by
  have hχ (j : Λ) : χ j ≠ 0 := by
    intro h
    have he := congrArg χ (mul_inv_cancel j)
    rw [map_mul,h,zero_mul,map_one] at he
    exact zero_ne_one he
  have hev : recurrenceEval χ m (MonoidAlgebra.single a c * P) =
      c.eval (m : K) * χ a ^ m * recurrenceEval χ m P := by
    rw [map_mul,recurrenceEval,orbitEval_single]
    rfl
  rw [hev] at hn ⊢
  have hc := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  rw [map_mul χ, map_mul, Real.log_mul (w.abv.pos (hχ a)).ne' (w.abv.pos (hχ b)).ne',
    map_mul, Real.log_mul (w.abv.pos (left_ne_zero_of_mul hn)).ne'
      (w.abv.pos (right_ne_zero_of_mul hn)).ne', map_mul,
    Real.log_mul (w.abv.pos hc).ne' (w.abv.pos (pow_ne_zero m (hχ a))).ne', map_pow,
    Real.log_pow]
  linarith only [negative_log_le_height w _ hc]

set_option maxHeartbeats 1800000 in
theorem expanding_bound (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (H : R) (γ : Λ) (hγ : γ ∈ H.coeff.support)
    (S : Set (FinPlace K)) (w : FinPlace K) (hw : w ∉ S) (hv : 1 < w.valuation K (χ γ)) :
    ∃ M : ℕ, ∀ m : ℕ, recurrenceEval χ m H ∈ S.integer K → m < M := by
  have hH : H ≠ 0 := by intro he; simp [he] at hγ
  obtain ⟨b,hb⟩ := recurrence_nonzero g hg hind χ hχ hinj H hH
  obtain ⟨n,p,e,a,c,_,hp,hd,ht,he⟩ := expansion_factors H hH
  rw [he] at hb hγ ⊢
  obtain ⟨a',ha',j,hj,rfl⟩ := support_product_pair _ _ _ hγ
  have ha : a = a' := by
    by_contra h
    apply Finsupp.mem_support_iff.mp ha'
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right h]
  subst a'
  have ha' : 1 < w.abv (χ (a * j)) :=
    lt_of_not_ge fun h => hv.not_ge ((w.abv_le_one_iff _).mp h)
  obtain ⟨N,r,A,B,hr,h⟩ := prime_product_budget g hg hind χ hχ hinj p hp hd ht e w _
    (mul_pos (Place.fin w).weight_pos (Real.log_pos ha'))
  obtain ⟨d,f,hc⟩ := polynomial_log_cost c
  refine finite_from_expansion χ S _ (a * j) w hw (max (b + 1) N) r (A + d) (B + f) hr ?_
  intro m hm
  obtain ⟨hbm,hNm⟩ := max_le_iff.mp hm
  exact (single_product_mass χ w a j c _ m (hb m hbm)).trans
    ((add_le_add (h m hNm j hj) (hc m ((Nat.succ_pos b).trans_le hbm))).trans_eq (by ring))

end Q474.Counter

import Q474.Arithmetic.UnitGuard
import Q474.Decision.LaurentSupport

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι]
local notation "L" => AddMonoidAlgebra K (Option ι → ℤ)

theorem effective_single_unit :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ INPUT x : AddMonoidAlgebra K (ι → ℤ),
      ALL _ : IsUnit x, FIND z : (ι → ℤ) × K,
        z.2 ≠ 0 ∧ x = AddMonoidAlgebra.single z.1 z.2) := by
  eff_intro' ι K x hx
  eff_search
  · let e := AddMonoidAlgebra.toMultiplicative K (ι → ℤ)
    obtain ⟨b,c,hc,hb⟩ := laurent_unit_single (hx.map e)
    refine ⟨(b.toAdd,c),hc,e.injective ?_⟩
    rw [hb]
    simp [e]
  · eff
  · eff_intro z
    eff_apply can_semi_of_decide
    eff

variable [NumberField K]

theorem UnitGuard.valuation {xs : List K} {H : ℕ} (h : UnitGuard xs H)
    {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ H) {x : K} (hx : x ∈ xs) (hn : x ≠ 0) :
    v.valuation K x = 1 := by
  have hz := h.2 v hv x hx hn
  change -WithZero.log (v.valuation K x) = 0 at hz
  have he := neg_eq_zero.mp hz
  have hne := (v.valuation K).ne_zero_iff.mpr hn
  rw [← WithZero.exp_log hne,he,WithZero.exp_zero]

theorem unitGuard_single {xs : List K} {H : ℕ} (h : UnitGuard xs H)
    (g : ι → K) (hg : ∀ i, g i ≠ 0) (hmem : ∀ i, g i ∈ xs)
    {c : K} (hc : c ≠ 0) (hcmem : c ∈ xs) (b : Option ι → ℤ)
    {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ H)
    {m : ℕ} (hm : 0 < m) (hmv : v.valuation K (m : K) = 1) :
    (Counter.placeOrder v K).ord
      (torusEvaluation (orbitTuple g hg m) (AddMonoidAlgebra.single b c)) = 0 := by
  have hb (i : Option ι) : v.valuation K (orbitTuple g hg m i : K) = 1 := by
    cases i with
    | none => simpa [orbitTuple,hm] using hmv
    | some i => simp [orbitTuple,map_pow,h.valuation hv (hmem i) (hg i)]
  rw [torusEvaluation_single]
  change -WithZero.log (v.valuation K _) = 0
  simp only [map_mul,map_prod,map_zpow₀,hb,h.valuation hv hcmem hc,one_zpow,
    Finset.prod_const_one,mul_one,WithZero.log_one,neg_zero]

end
end Q474.Arithmetic

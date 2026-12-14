import Q474.Arithmetic.GuardSingle
import Q474.Decision.SIntegerCriterion

namespace Q474.Arithmetic
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
local notation "L" => AddMonoidAlgebra K (Option ι → ℤ)

def QuotientGuard (g : ι → K) (hg : ∀ i, g i ≠ 0) (z : 𝓞 K) (x y : L) (H : ℕ) : Prop :=
  0 < H ∧ ∀ v : FinPlace K, ¬ v.resPrime.val ∣ H → v ∉ placeSupport z ∧
    ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 →
      let ev := torusEvaluation (orbitTuple g hg m)
      (Counter.placeOrder v K).ord (ev x) = 0 ∧ (Counter.placeOrder v K).ord (ev y) = 0

theorem effective_quotient_guard :
    Can (ALL (ι K : Type) [Fintype ι] [Field K] [NumberField K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : ι → K) (b : K)
        (x y : AddMonoidAlgebra K (Option ι → ℤ)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel)
        (hg : ∀ i, g i ≠ 0) (z : 𝓞 K) (_ : b = (z : K)) (_ : z ≠ 0)
        (_ : IsUnit x) (_ : IsUnit y),
      FIND H : ℕ, QuotientGuard g hg z x y H) := by
  eff_intro' ι K +fd a rel g b x y hgen ha hr hg z hb hz hx hy
  eff_obtain s hs := fd eff_snd
  eff_obtain u hu := effective_single_unit (Option ι) K x hx
  · eff
  · eff
  · eff
  eff_obtain w hw := effective_single_unit (Option ι) K y hy
  · eff
  · eff
  · eff
  let xs := b :: u.2 :: w.2 :: (s.map g)
  eff_obtain H hH := effective_unit_guard K a rel xs hgen ha hr
  · eff
  · eff
  · eff
  · eff
  · unfold xs
    eff
  eff_use H
  · eff
  refine ⟨hH.1,fun v hv => ⟨?_,?_⟩⟩
  · intro he
    have hval : v.valuation K (algebraMap (𝓞 K) K z) = 1 := by
      change v.valuation K (z : K) = 1
      rw [← hb]
      exact hH.valuation hv List.mem_cons_self (fun h => hz (Subtype.ext (hb.symm.trans h)))
    rw [v.valuation_of_algebraMap] at hval
    exact ((v.intValuation_lt_one_iff_mem z).mpr he).ne hval
  intro m hm hm'
  have hmem (i) : g i ∈ xs := by
    simp only [xs,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨i,hs i,rfl⟩)))
  dsimp only
  rw [hu.2,hw.2]
  exact ⟨unitGuard_single hH g hg hmem hu.1 (by simp [xs]) _ hv hm hm',
    unitGuard_single hH g hg hmem hw.1 (by simp [xs]) _ hv hm hm'⟩

end
end Q474.Arithmetic


import Q475.AlgebraicSupport
import Q475.AlgebraicProjection
import Q475.NumberSupport

namespace Q475
open Polynomial
private theorem project_poly {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra K L]
    (g : ℂ →ₗ[K] L) (p : ℂ[X]) :
    ∃ q : L[X], ∀ d : ℤ, q.eval (d : L) = g (p.eval (d : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨a+b,fun d => by rw [eval_add,ha,hb,eval_add,map_add]⟩
  | monomial n c =>
    refine ⟨monomial n (g c),fun d => ?_⟩
    rw [eval_monomial,eval_monomial,mul_comm,mul_comm c,← Int.cast_pow,← Int.cast_pow,
      ← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]

theorem algebraicSupport_proved : AlgebraicSupport := by
  classical
  intro r α ha halg hi I inst p
  let K := IntermediateField.adjoin ℚ (Set.range α)
  let : Finite (Set.range α) := (Set.finite_range α).to_subtype
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨t,rfl⟩
    exact (halg t).isIntegral)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let β : Fin r → K := fun t => ⟨α t,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self t)⟩
  let c := fun a : Σ i, Fin ((p i).natDegree+1) => (p a.1).coeff a.2
  let W := Submodule.span K (Set.range c)
  let : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  obtain ⟨L,fL,nL,aL,g,hg⟩ := algebraic_projection K W
  choose q hq using fun i => project_poly g (p i)
  let γ := fun t => algebraMap K L (β t)
  have hγ (t) : γ t ≠ 0 := by
    intro he
    have e : β t = 0 := (algebraMap K L).injective (he.trans (map_zero _).symm)
    exact ha t (congrArg Subtype.val e)
  have hi' (z : Fin r → ℤ) (he : (∏ t, γ t ^ z t) = 1) : ∀ t, z t = 0 := by
    have h : (∏ t, β t ^ z t) = 1 := by
      apply (algebraMap K L).injective
      simpa only [map_prod,map_zpow₀,map_one,γ] using he
    apply hi
    simpa only [map_prod,map_zpow₀,map_one,show ∀ t, algebraMap K ℂ (β t) = α t from fun t => rfl]
      using congrArg (algebraMap K ℂ) h
  obtain ⟨D,hD,h⟩ := number_support γ hγ hi' q
  refine ⟨D,hD,?_⟩
  intro d x hs hn
  let y := fun i => ∏ t, β t ^ (x i t)
  have hy (i) : (p i).eval (d : ℂ) * ∏ t, α t ^ (x i t) = y i • (p i).eval (d : ℂ) := by
    rw [mul_comm, Algebra.smul_def]
    simp only [y,map_prod,map_zpow₀,show ∀ t, algebraMap K ℂ (β t) = α t from fun t => rfl]
  have hm (i) : (p i).eval (d : ℂ) ∈ W := by
    rw [eval_eq_sum_range]
    refine W.sum_mem fun n hn' => ?_
    have hmem : (p i).coeff n ∈ W := Submodule.subset_span
      (Set.mem_range.mpr ⟨⟨i,⟨n,Finset.mem_range.mp hn'⟩⟩,rfl⟩ : (p i).coeff n ∈ Set.range c)
    rw [mul_comm,← Int.cast_pow,← zsmul_eq_mul]
    exact W.toAddSubgroup.zsmul_mem hmem _
  have he (R : Finset I) :
      (∑ i ∈ R, (q i).eval (d : L) * ∏ t, γ t ^ (x i t)) =
        g (∑ i ∈ R, (p i).eval (d : ℂ) * ∏ t, α t ^ (x i t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy,map_smul,hq,Algebra.smul_def,mul_comm]
    simp only [y,map_prod,map_zpow₀,γ]
  apply h d x
  · rw [he,hs,map_zero]
  intro R hR hne e
  rw [he] at e
  apply hn R hR hne
  apply hg _ _ e
  exact W.sum_mem fun i _ => by rw [hy]; exact W.smul_mem _ (hm i)

#print axioms algebraicSupport_proved
end Q475


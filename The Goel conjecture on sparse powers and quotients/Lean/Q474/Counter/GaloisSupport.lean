import Q474.Counter.LiftAction
import Q474.Counter.RootOrbit
import Q474.Counter.RootSupport

/-! The finite root orbit and the actual support on a progression. -/

namespace Q474.Counter

open Polynomial

variable {K Γ ι : Type*} [Field K] [Algebra ℚ K] [CommGroup Γ] [Fintype ι]

def forgetAlg (K : Type*) [Field K] [Algebra ℚ K] :
    (K ≃ₐ[ℚ] K) →* (K ≃+* K) where
  toFun σ := σ.toRingEquiv
  map_one' := by ext; rfl
  map_mul' σ τ := by ext; rfl

theorem galois_transitive_support [Normal ℚ K] {f : ℚ[X]}
    (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) {w : ℕ} (hw : 0 < w)
    (χ : Γ →* Kˣ) (hinj : Function.Injective χ) (g : ι → Γ)
    (hg : ∀ i, χ (g i) = b i ^ w) (hgen : Subgroup.closure (Set.range g) = ⊤)
    {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    ∃ action : DistribMulAction (K ≃ₐ[ℚ] K) (Additive Γ),
      letI := action
      ∀ x ∈ (rootForm g c).coeff.support, ∀ y ∈ (rootForm g c).coeff.support,
        ∃ σ : K ≃ₐ[ℚ] K, σ • x = y := by
  have stable : ∀ σ i, ∃ j, forgetAlg K σ (χ (g i) : K) = (χ (g j) : K) := by
    intro σ i
    obtain ⟨j, hj⟩ := rootFamily_pow_stable hf b hb hall w σ i
    exact ⟨j, by rw [hg i, hg j, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact hj⟩
  letI action := liftAction χ g (forgetAlg K) hgen stable hinj
  refine ⟨action, ?_⟩
  intro x hx y hy
  have hgi := rootFamily_index_injective b hnt hw χ g hg
  obtain ⟨i, rfl⟩ := (mem_rootForm_support hgi hc).mp hx
  obtain ⟨j, rfl⟩ := (mem_rootForm_support hgi hc).mp hy
  obtain ⟨σ, hσ⟩ := rootFamily_pow_transitive hf b hb w i j
  refine ⟨σ, ?_⟩
  apply Additive.toMul.injective
  apply hinj
  apply Units.ext
  have he := liftAction_spec χ g (forgetAlg K) hgen stable hinj σ (Additive.ofMul (g i))
  apply Eq.trans he.symm
  change σ (χ (g i) : K) = (χ (g j) : K)
  rw [hg i, hg j, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact hσ

end Q474.Counter

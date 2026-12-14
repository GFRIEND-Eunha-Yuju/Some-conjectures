import Q474.Arithmetic.RawDivision
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! The monic gcd of the actual merged denominator coefficients, including
constant denominators, and scalar multiplication of the numerator. -/
namespace Q474.Arithmetic
open MonoidAlgebra Q474.Decision OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K Γ : Type*} [Field K] [CommGroup Γ]

def monicContent (G : List (K × Polynomial K)) : Polynomial K :=
  let c := listContent (G.map Prod.snd)
  Polynomial.C c.leadingCoeff⁻¹ * c

theorem content_nonzero {G : List (K × Polynomial K)} (hg : G ≠ [])
    (hn : ∀ z ∈ G, z.2 ≠ 0) : listContent (G.map Prod.snd) ≠ 0 := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil G hg
  have h := (dvd_listContent_iff (G.map Prod.snd) _).mp (dvd_refl _) z.2
    (List.mem_map.mpr ⟨z,hz,rfl⟩)
  intro he
  rw [he,zero_dvd_iff] at h
  exact hn z hz h

theorem monicContent_monic {G : List (K × Polynomial K)} (hg : G ≠ [])
    (hn : ∀ z ∈ G, z.2 ≠ 0) : (monicContent G).Monic := by
  unfold monicContent Polynomial.Monic
  dsimp only
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (content_nonzero hg hn))]

theorem dvd_monicContent_iff {G : List (K × Polynomial K)} (hg : G ≠ [])
    (hn : ∀ z ∈ G, z.2 ≠ 0) (c : Polynomial K) :
    c ∣ monicContent G ↔ ∀ z ∈ G, c ∣ z.2 := by
  let p := listContent (G.map Prod.snd)
  have hu : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr (content_nonzero hg hn)))).map Polynomial.C
  change c ∣ Polynomial.C p.leadingCoeff⁻¹ * p ↔ _
  rw [hu.dvd_mul_left, dvd_listContent_iff]
  exact ⟨fun h z hz => h _ (List.mem_map.mpr ⟨z,hz,rfl⟩), by
    intro h q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact h z hz⟩

def scalarTerms (q : Polynomial K) (F : List (K × Polynomial K)) : List (K × Polynomial K) :=
  F.map fun z => (z.1, q * z.2)

theorem scalarTerms_eval (q : Polynomial K) (F : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (scalarTerms q F) m = q.eval (m : K) * evalTermList F m := by
  simp only [evalTermList, scalarTerms, List.map_map, Function.comp_def, Polynomial.eval_mul,
    mul_assoc, List.sum_map_mul_left]

theorem model_scalar {χ : Γ →* Kˣ} {F : List (K × Polynomial K)}
    {P : MonoidAlgebra (Polynomial K) Γ} (h : Models χ F P) (q : Polynomial K) (hq : q ≠ 0) :
    Models χ (scalarTerms q F) (single 1 q * P) := by
  have he (γ : Γ) : γ ∈ (single 1 q * P).coeff.support ↔ γ ∈ P.coeff.support := by
    simp only [Finsupp.mem_support_iff, coeff_single_one_mul, mul_ne_zero_iff, and_iff_right hq]
  refine ⟨fun m => ?_, fun γ hγ => ?_, fun z hz => ?_⟩
  · rw [scalarTerms_eval, h.1, map_mul]
    unfold recurrenceEval
    rw [orbitEval_single, map_one, one_pow, mul_one]
    rfl
  · rw [coeff_single_one_mul]
    exact List.mem_map.mpr ⟨_,h.2.1 _ ((he γ).mp hγ),rfl⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨γ,hγ,hχ⟩ := h.2.2 t ht
    exact ⟨γ,(he γ).mpr hγ,hχ⟩

theorem model_zero_iff {χ : Γ →* Kˣ} {F : List (K × Polynomial K)}
    {P : MonoidAlgebra (Polynomial K) Γ} (h : Models χ F P) : P = 0 ↔ F = [] := by
  constructor
  · rintro rfl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨γ,hγ,_⟩ := h.2.2 z hz
    simp at hγ
  · rintro rfl
    apply MonoidAlgebra.coeff_eq_zero.mp
    apply Finsupp.support_eq_empty.mp
    apply Finset.eq_empty_of_forall_notMem
    intro γ hγ
    exact List.not_mem_nil (h.2.1 γ hγ)

theorem effective_monicContent :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT G : List (K × Polynomial K), getE (monicContent G)) := by
  eff_intro' K G
  eff_have : getE (listContent (G.map Prod.snd))
  · eff_apply effective_listContent K _ <;> eff
  unfold monicContent
  eff

end
end Q474.Arithmetic

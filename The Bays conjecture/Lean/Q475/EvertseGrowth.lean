import Mathlib
import Evertse1984.PolynomialValues
import DiophantineApproximation.DecomposableForm

namespace Q475
open NumberField IsDedekindDomain Height Module Polynomial
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

theorem support_places {r : ℕ} (α : Fin r → Kˣ) (p : I → K[X]) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ t, α t ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      ∀ i (d : ℤ), (p i).eval (d : K) ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
  classical
  choose T hT using fun i ↦ exists_finset_mem_unit (α i)
  obtain ⟨S,hs,hc⟩ := exists_finset_forall_mem_integer (Finset.univ.biUnion T)
    (fun c : Σ i, Fin ((p i).natDegree + 1) ↦ (p c.1).coeff c.2)
  refine ⟨S,fun t => mem_unit_of_subset ?_ (hT t),?_⟩
  · exact fun x hx => hs (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩)
  intro i d
  rw [eval_eq_sum_range]
  exact sum_mem fun n hn => mul_mem (hc ⟨i,⟨n,Finset.mem_range.mp hn⟩⟩) (pow_mem (intCast_mem _ d) n)

theorem support_growth (f : I → K[X]) :
    ∃ C ≥ (1 : ℝ), ∃ N : ℕ, ∀ i (t : ℤ),
      mulHeight₁ ((f i).eval (t : K)) ≤ C * (2 + ‖t‖) ^ N := by
  choose C hC h using fun i ↦ (f i).exists_pos_forall_mulHeight₁_eval_le (K := K)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, by linarith, finrank ℚ K * ∑ i, (f i).natDegree, fun i t ↦ ?_⟩
  have hr : 1 ≤ 2 + ‖t‖ := by linarith [norm_nonneg t]
  have ht : max |(t : ℝ)| 1 ≤ 2 + ‖t‖ := max_le (by rw [Int.norm_eq_abs]; linarith) hr
  refine (h i (t : K)).trans ?_
  rw [mulHeight₁_intCast, ← pow_mul]
  refine mul_le_mul ?_ ((pow_le_pow_left₀ (by positivity) ht _).trans
    (pow_le_pow_right₀ hr (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun i ↦ (f i).natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))))) (by positivity) (by linarith)
  have := Finset.single_le_sum (f := C) (fun i _ ↦ (hC i).le) (Finset.mem_univ i)
  linarith

theorem support_log_bound {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (N m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 2 ≤ t →
      Real.log (B * (C * t ^ N) ^ m) + 2 ≤ D * Real.log t := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb := Real.log_nonneg hB
  have hc := Real.log_nonneg hC
  refine ⟨(Real.log B + m * Real.log C + 2) / Real.log 2 + m * N,by positivity,?_⟩
  intro t ht
  have hp : 0 < t := by linarith
  have hb' : 0 < B := by linarith
  have hc' : 0 < C := by linarith
  rw [Real.log_mul hb'.ne' (by positivity),Real.log_pow,Real.log_mul hc'.ne' (by positivity),Real.log_pow]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<2) ht)
    (by positivity : 0 ≤ (Real.log B + m * Real.log C + 2) / Real.log 2)
  rw [div_mul_cancel₀ _ h2.ne'] at h
  linarith
end Q475

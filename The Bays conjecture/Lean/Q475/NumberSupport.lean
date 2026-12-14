import Q475.EvertseRatio
import Q475.EvertseGrowth
import Q475.LaurentHeight

namespace Q475
open NumberField IsDedekindDomain Height Polynomial
variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

theorem number_support {r : ℕ} (α : Fin r → K) (ha : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) (p : I → K[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (x : I → Fin r → ℤ),
      (∑ a, (p a).eval (d : K) * ∏ t, α t ^ (x a t)) = 0 →
      (∀ R : Finset I, R.Nonempty → R ≠ Finset.univ →
        (∑ a ∈ R, (p a).eval (d : K) * ∏ t, α t ^ (x a t)) ≠ 0) →
      ∀ v w, ‖x v - x w‖ ≤ C * Real.log (2 + ‖d‖) := by
  classical
  let β := fun t => Units.mk0 (α t) (ha t)
  obtain ⟨S,hβ,hp⟩ := support_places β p
  obtain ⟨B,hB,hE⟩ := evertse_ratio S I
  obtain ⟨C,hC,N,hN⟩ := support_growth p
  obtain ⟨D,hD,hd⟩ := support_log_bound hB hC N (Fintype.card I * 2 + 2)
  obtain ⟨A,hA,hn⟩ := exponent_norm_height α ha hi
  refine ⟨A*D,by positivity,?_⟩
  intro d x hs hsub v w
  have ht : 2 ≤ 2 + ‖d‖ := by linarith [norm_nonneg d]
  by_cases he : v = w
  · rw [he,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  let u := fun i => ∏ t, β t ^ (x i t)
  have hu : ∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K :=
    fun i => prod_mem fun t _ => zpow_mem (hβ t) _
  have eu (i : I) : (u i : K) = ∏ t, α t ^ (x i t) := by
    simp [u,β,Units.val_zpow_eq_zpow_val]
  let a := fun i => (p i).eval (d : K)
  have ha0 (i : I) : a i ≠ 0 := by
    have hn' : ({i} : Finset I) ≠ Finset.univ := by
      intro e
      have h (j : I) : j = i := Finset.mem_singleton.mp (e.symm ▸ Finset.mem_univ j : j ∈ ({i} : Finset I))
      exact he ((h v).trans (h w).symm)
    intro e
    apply hsub {i} (Finset.singleton_nonempty _) hn'
    rw [Finset.sum_singleton,show (p i).eval (d : K) = 0 from e,zero_mul]
  have h := hE a u (fun i => hp i d) hu ha0 (by simpa only [eu,a] using hs)
    (by simpa only [eu,a] using hsub) v w
  let R := C * (2 + ‖d‖)^N
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  have hb : 0 ≤ B := by linarith
  have hr0 : 0 ≤ R := by linarith
  have hp' : (∏ k, mulHeight₁ (a k)) ≤ R ^ Fintype.card I := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (mulHeight₁_pos (a i)).le)
      (fun i _ => show mulHeight₁ (a i) ≤ R from hN i d)
  have hm : max B ((∏ k, mulHeight₁ (a k)) ^ 2) ≤ B * (R ^ Fintype.card I)^2 :=
    max_le (le_mul_of_one_le_right hb (one_le_pow₀ (one_le_pow₀ hr)))
      ((pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (mulHeight₁_pos _).le) hp' 2).trans
        (le_mul_of_one_le_left (by positivity) hB))
  have hfinal : mulHeight₁ (∏ t, α t ^ ((x v - x w) t)) ≤ B * R ^ (Fintype.card I * 2 + 2) := by
    simp only [Pi.sub_apply,zpow_sub₀ (ha _),Finset.prod_div_distrib,← eu]
    rw [pow_add,pow_mul,← mul_assoc]
    refine h.trans (mul_le_mul hm ?_ (mul_nonneg (mulHeight₁_pos _).le (mulHeight₁_pos _).le) (by positivity))
    rw [sq]
    exact mul_le_mul (hN w d) (hN v d) (mulHeight₁_pos _).le hr0
  rw [mul_assoc]
  refine (hn _).trans (mul_le_mul_of_nonneg_left ?_ hA)
  exact (add_le_add_left (Real.log_le_log (mulHeight₁_pos _) hfinal) 2).trans (hd _ ht)

end Q475

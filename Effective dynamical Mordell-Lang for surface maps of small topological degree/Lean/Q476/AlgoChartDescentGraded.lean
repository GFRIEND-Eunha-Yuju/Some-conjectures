import Q476.AlgoChartDescent

/-! Local division yields a homogeneous ground-field chart at every legal point. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L σ R : Type*} [Field K] [Field L] [CommRing R] {d : ℕ}

theorem component_mul_homogeneous (u v : MvPolynomial σ L) {m : ℕ}
    (hv : v.IsHomogeneous m) (n : ℕ) :
    homogeneousComponent (n + m) (u * v) = homogeneousComponent n u * v := by
  classical
  ext a
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  have degrees : ∀ b ∈ Finset.HasAntidiagonal.antidiagonal a, v.coeff b.2 ≠ 0 →
      (a.degree = n + m ↔ b.1.degree = n) := by
    intro b hb hn
    have hm : b.2.degree = m := by
      by_contra ne
      exact hn (hv.coeff_eq_zero ne)
    have hs : b.1.degree + b.2.degree = a.degree := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hb]
      simp only [Finsupp.degree_eq_weight_one, map_add]
    rw [← hs, hm, add_left_inj]
  by_cases ha : a.degree = n + m
  · rw [if_pos ha]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hn : v.coeff b.2 = 0
    · rw [hn, mul_zero, mul_zero]
    rw [coeff_homogeneousComponent, if_pos ((degrees b hb hn).mp ha)]
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hn : v.coeff b.2 = 0
    · exact mul_eq_zero_of_right _ hn
    rw [coeff_homogeneousComponent, if_neg (mt (degrees b hb hn).mpr ha), zero_mul]

theorem homogeneous_part_chart (π : MvPolynomial (Fin d) L →+* R)
    (graded : (RingHom.ker π).IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (F G : Fin d → MvPolynomial (Fin d) L)
    {m : ℕ} (degree : ∀ i, (F i).IsHomogeneous m)
    (cross : Cross (π ∘ F) (π ∘ G))
    (p : Ideal R) (j : Fin d) (nonzero : π (G j) ∉ p) :
    ∃ n : ℕ, Cross (π ∘ F) (π ∘ homogeneousComponent n ∘ G) ∧
      π (homogeneousComponent n (G j)) ∉ p := by
  classical
  have someDegree : ∃ n : ℕ, π (homogeneousComponent n (G j)) ∉ p := by
    by_contra! h
    apply nonzero
    rw [← sum_homogeneousComponent (G j), map_sum]
    exact p.sum_mem (fun n _ => h n)
  obtain ⟨n, hn⟩ := someDegree
  refine ⟨n, ?_, hn⟩
  intro i k
  have rel : G i * F k - G k * F i ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact cross i k
  have piece := homogeneousComponent_mem_of_mem graded rel (n + m)
  rw [map_sub, component_mul_homogeneous _ _ (degree k),
    component_mul_homogeneous _ _ (degree i), RingHom.mem_ker, map_sub, map_mul, map_mul,
    sub_eq_zero] at piece
  exact piece

variable [Algebra K L] [IsDomain R]

theorem regularAt_descend_chart (I : Ideal (MvPolynomial (Fin d) K))
    (π : MvPolynomial (Fin d) L →+* R) (surj : Function.Surjective π)
    (ker : RingHom.ker π = I.map (MvPolynomial.map (algebraMap K L)))
    (graded : (RingHom.ker π).IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (F : Fin d → MvPolynomial (Fin d) K) {m : ℕ} (degree : ∀ i, (F i).IsHomogeneous m)
    (generic : π ∘ MvPolynomial.map (algebraMap K L) ∘ F ≠ 0)
    (p : Ideal R) (regular : RegularAt (π ∘ MvPolynomial.map (algebraMap K L) ∘ F) p) :
    ∃ H : Fin d → MvPolynomial (Fin d) K, (∃ n : ℕ, ∀ i, (H i).IsHomogeneous n) ∧
      Cross (π ∘ MvPolynomial.map (algebraMap K L) ∘ F)
        (π ∘ MvPolynomial.map (algebraMap K L) ∘ H) ∧
      ∃ j, π (MvPolynomial.map (algebraMap K L) (H j)) ∉ p := by
  classical
  obtain ⟨g, cross, j, nonzero⟩ := (regularAt_iff _ generic p).mp regular
  choose G hG using fun i => surj (g i)
  have eq : π ∘ G = g := funext hG
  have extended : ∀ i, (MvPolynomial.map (algebraMap K L) (F i)).IsHomogeneous m := by
    intro i a ha
    rw [coeff_map] at ha
    exact degree i (fun hz => ha (by rw [hz, map_zero]))
  obtain ⟨n, hcross, hn⟩ := homogeneous_part_chart π graded
    (MvPolynomial.map (algebraMap K L) ∘ F) G extended
    (by rw [eq]; exact cross) p j (by rw [hG]; exact nonzero)
  obtain ⟨H, hH, crossH, out⟩ := descend_chart I π ker F (homogeneousComponent n ∘ G)
    (fun i => homogeneousComponent_isHomogeneous n (G i)) hcross p j hn
  exact ⟨H, ⟨n, hH⟩, crossH, j, out⟩

end Q476.Algo.LocalCharts

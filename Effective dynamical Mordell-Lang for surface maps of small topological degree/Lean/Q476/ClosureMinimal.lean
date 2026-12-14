import Q476.ClosureHomogeneous
import Q476.ClosureCone

/-! Homogeneous separators for distinct minimal primes. -/
namespace Q476.Algo
open MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d n : ℕ} (I : Ideal (MvPolynomial (Fin d) K))

theorem minimal_cover (x : NormalPoint K d) :
    x.val ∈ zeroLocus K I ↔ ∃ J ∈ I.minimalPrimes, x.val ∈ zeroLocus K J := by
  constructor
  · intro hx
    letI : (RingHom.ker (eval x.val)).IsPrime := RingHom.ker_isPrime (eval x.val)
    have h : I ≤ RingHom.ker (eval x.val) := fun _ hg => hx _ hg
    obtain ⟨J,hJ,hker⟩ := Ideal.exists_minimalPrimes_le h
    exact ⟨J,hJ,fun _ hg => hker hg⟩
  · rintro ⟨J,hJ,hx⟩
    exact fun g hg => hx g (hJ.1.2 hg)

theorem radical_cover (x : Fin d → K) :
    x ∈ zeroLocus K I.radical ↔ x ∈ zeroLocus K I := by
  constructor
  · exact fun hx g hg => hx g (Ideal.le_radical hg)
  · intro hx g hg
    obtain ⟨n,hn⟩ := hg
    have h : eval x (g ^ n) = 0 := hx _ hn
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h

theorem minimal_factor (J H : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (hJ : J ∈ I.minimalPrimes) (hH : H ∈ I.minimalPrimes) (hne : H ≠ J) :
    ∃ g : MvPolynomial (Fin d) K, ∃ m, g.IsHomogeneous m ∧ g ∈ H ∧ g ∉ J := by
  by_contra! no
  have le : H ≤ J := by
    intro f hf
    rw [← sum_homogeneousComponent f]
    exact J.sum_mem fun m _ => no _ m (homogeneousComponent_isHomogeneous m f)
      (homogeneousComponent_mem_of_mem (minimal_homogeneous I H hi hH) hf m)
  exact hne (le_antisymm le (hJ.2 hH.1 le))

theorem minimal_separator (J : Fin n → Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (hJ : ∀ i, J i ∈ I.minimalPrimes) (inj : Function.Injective J) (i : Fin n) :
    ∃ g : MvPolynomial (Fin d) K, ∃ m, g.IsHomogeneous m ∧ g ∉ J i ∧
      ∀ j, j ≠ i → g ∈ J j := by
  classical
  letI : (J i).IsPrime := (hJ i).1.1
  have factor (j : Fin n) : ∃ g : MvPolynomial (Fin d) K, ∃ m, g.IsHomogeneous m ∧
      g ∉ J i ∧ (j ≠ i → g ∈ J j) := by
    by_cases h : j = i
    · exact ⟨1,0,isHomogeneous_one _ _, (hJ i).1.1.one_notMem,
        fun hne => (hne h).elim⟩
    obtain ⟨g,m,hm,hg,hout⟩ := minimal_factor I (J i) (J j) hi (hJ i) (hJ j)
      (fun eq => h (inj eq))
    exact ⟨g,m,hm,hout,fun _ => hg⟩
  choose g m hg using factor
  refine ⟨∏ j, g j, ∑ j, m j, IsHomogeneous.prod _ _ _ (fun j _ => (hg j).1), ?_, ?_⟩
  · change ∏ j, g j ∈ (J i).primeCompl
    exact prod_mem fun j _ => (hg j).2.1
  · intro j h
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_left _ _ ((hg j).2.2 h)

theorem minimal_irredundant [IsAlgClosed K]
    (J : Fin n → Ideal (MvPolynomial (Fin d) K)) [∀ i, (J i).IsPrime]
    (hom : ∀ i, (J i).IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (inhabited : ∀ i, ∃ x : NormalPoint K d, x.val ∈ zeroLocus K (J i))
    (i : Fin n)
    (sep : ∃ g : MvPolynomial (Fin d) K, ∃ m, g.IsHomogeneous m ∧ g ∉ J i ∧
      ∀ j, j ≠ i → g ∈ J j) :
    ∃ x : NormalPoint K d, x.val ∈ zeroLocus K (J i) ∧
      ∀ j, j ≠ i → x.val ∉ zeroLocus K (J j) := by
  obtain ⟨g,m,hm,hout,hother⟩ := sep
  obtain ⟨x,hx⟩ := inhabited i
  obtain ⟨k,hk,_⟩ := x.property
  by_contra no
  have mem : X k * g ∈ J i := by
    apply cone_mem_of_vanish
    intro v hv
    rw [map_mul,eval_X]
    by_cases hv0 : v = 0
    · rw [hv0,Pi.zero_apply,zero_mul]
    obtain ⟨z,hz,t,rfl⟩ := cone_normalize (J i) (hom i) v hv hv0
    rw [hm.eval_smul]
    have vanish : eval z.val g = 0 := by
      by_contra hn
      exact no ⟨z,hz,fun j hj he => hn (he _ (hother j hj))⟩
    rw [vanish,mul_zero,mul_zero]
  rcases (inferInstance : (J i).IsPrime).mem_or_mem mem with h | h
  · have he : eval x.val (X k : MvPolynomial (Fin d) K) = 0 := hx _ h
    rw [eval_X,hk] at he
    exact one_ne_zero he
  · exact hout h

end Q476.Algo

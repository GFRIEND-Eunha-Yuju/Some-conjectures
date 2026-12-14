import Q473.HeightBridge.CoordinateIdeal

namespace Q473.Height

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A D k : Type*} [Field k]

/-- An ordinary prime containing the equations and all the chart forms
must contain every coordinate. -/
theorem coordinate_radical_of_prime_cover (I : Ideal (MvPolynomial D k))
    (Q : A → MvPolynomial D k)
    (hcover : ∀ p : Ideal (MvPolynomial D k), p.IsPrime → I ≤ p →
      (∃ i, X i ∉ p) → ∃ a, Q a ∉ p) :
    ∀ i, X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical := by
  intro i
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hle, hp⟩
  obtain ⟨hI, hQ⟩ := sup_le_iff.mp hle
  by_contra hi
  obtain ⟨a, ha⟩ := hcover p hp hI ⟨i, hi⟩
  exact ha (hQ (Ideal.subset_span ⟨a, rfl⟩))

/-- The homogeneous radical theorem permits the same argument using
only homogeneous primes. The forms can have distinct degrees. -/
theorem coordinate_radical_of_homogeneous_prime_cover (I : Ideal (MvPolynomial D k))
    (Q : A → MvPolynomial D k)
    (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (hQ : ∀ a, ∃ n, (Q a).IsHomogeneous n)
    (hcover : ∀ p : Ideal (MvPolynomial D k), p.IsPrime →
      p.IsHomogeneous (homogeneousSubmodule D k) → I ≤ p →
      (∃ i, X i ∉ p) → ∃ a, Q a ∉ p) :
    ∀ i, X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical := by
  have hg : (Ideal.span (Set.range Q)).IsHomogeneous (homogeneousSubmodule D k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := hQ a
    exact ⟨n, hn⟩
  intro i
  rw [(hI.sup hg).radical_eq, Submodule.mem_sInf]
  rintro p ⟨hh, hle, hp⟩
  obtain ⟨hIp, hQp⟩ := sup_le_iff.mp hle
  by_contra hi
  obtain ⟨a, ha⟩ := hcover p hp hh hIp ⟨i, hi⟩
  exact ha (hQp (Ideal.subset_span ⟨a, rfl⟩))

/-- Standard opens covering the closed projective locus of I force
the variables to lie in the radical of the equations and chart forms. -/
theorem coordinate_radical_of_projective_cover (I : Ideal (MvPolynomial D k))
    (Q : A → MvPolynomial D k)
    (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (hQ : ∀ a, ∃ n, (Q a).IsHomogeneous n)
    (hcover : ∀ p : ProjectiveSpectrum (homogeneousSubmodule D k),
      I ≤ p.asHomogeneousIdeal.toIdeal →
      ∃ a, p ∈ ProjectiveSpectrum.basicOpen (homogeneousSubmodule D k) (Q a)) :
    ∀ i, X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical := by
  apply coordinate_radical_of_homogeneous_prime_cover I Q hI hQ
  intro p hp hh hIp hmiss
  obtain ⟨i, hi⟩ := hmiss
  let y : ProjectiveSpectrum (homogeneousSubmodule D k) :=
    ⟨⟨p, hh⟩, hp, by
      intro h
      apply hi
      exact h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule D k)
        (show 0 < (1 : ℕ) by decide) (isHomogeneous_X k i))⟩
  obtain ⟨a, ha⟩ := hcover y hIp
  exact ⟨a, (ProjectiveSpectrum.mem_basicOpen _ _ _).mp ha⟩

end Q473.Height

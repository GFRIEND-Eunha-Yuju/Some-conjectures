import TestDiscrepancy56Evaluation

/-! A sharp lower bound on the number of distinct values forces vanishing of the
localized Kähler differentials. No freeness assumption on the Stein algebra. -/
noncomputable section
namespace Q478.Discrepancy56
open Polynomial
open scoped KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι]

/-- An integral equation of degree at most the number of distinct specializations
has only simple roots after specialization. -/
lemma full_roots (P : ℂ[X]) (hp : P.Monic) (a : ι → ℂ) (ha : Function.Injective a)
    (hr : ∀ i, P.eval (a i) = 0) (hd : P.natDegree ≤ Fintype.card ι) : P.Separable := by
  classical
  have hdiv : (∏ i, (X - C (a i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · exact fun i _ j _ hij ↦ pairwise_coprime_X_sub_C ha hij
    · exact fun i _ ↦ dvd_iff_isRoot.mpr (hr i)
  have h := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C a Finset.univ) hp hdiv
    (by simpa using hd)
  rw [h]
  exact separable_prod_X_sub_C_iff.mpr ha

/-- Every element is the difference of two separating elements (one scaled). -/
lemma tilt (a u : ι → ℂ) (ha : Function.Injective a) :
    ∃ n : ℕ, Function.Injective (fun i ↦ u i + n * a i) := by
  let bad (ij : ι × ι) := (u ij.2 - u ij.1) / (a ij.1 - a ij.2)
  have h := (Set.finite_range bad).preimage (Nat.cast_injective (R := ℂ)).injOn
  obtain ⟨n, hn⟩ := h.exists_notMem
  refine ⟨n, fun i j he ↦ by_contra fun hij ↦ hn ⟨(i,j), ?_⟩⟩
  change (u j - u i) / (a i - a j) = (n : ℂ)
  apply (div_eq_iff (sub_ne_zero.mpr (ha.ne hij))).mpr
  dsimp only at he
  linear_combination -he

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Equality in the distinct-root bound kills all differentials, not just that of a
single primitive element. The argument does not use finite flatness or monogenicity. -/
theorem unramified_of_many_values (e : A →+* ℂ) (v : ι → B →+* ℂ)
    (he : ∀ i, (v i).comp (algebraMap A B) = e)
    (t : B) (ht : Function.Injective (fun i ↦ v i t))
    (hm : ∀ u : B, ∃ P : A[X], P.Monic ∧ P.natDegree ≤ Fintype.card ι ∧ aeval u P = 0)
    (b : ι) (q : Ideal B) [q.IsPrime] (hq : ∀ u, u ∈ q ↔ v b u = 0) :
    Algebra.IsUnramifiedAt A q := by
  let S := Localization.AtPrime q
  let j := IsScalarTower.toAlgHom A B S
  let D := KaehlerDifferential.D A S
  have hd (u : B) (hu : Function.Injective (fun i ↦ v i u)) : D (j u) = 0 := by
    obtain ⟨P, hP, hn, hz⟩ := hm u
    have hroot (i : ι) : (P.map e).eval (v i u) = 0 := by
      rw [eval_map, ← he i, ← hom_eval₂]
      change v i (aeval u P) = 0
      rw [hz, map_zero]
    have hsep := full_roots _ (hP.map e) _ hu hroot (by rw [hP.natDegree_map]; exact hn)
    have hne : aeval u (derivative P) ∉ q := by
      rw [hq]
      change v b ((derivative P).eval₂ (algebraMap A B) u) ≠ 0
      rw [hom_eval₂, he b, ← eval_map, ← derivative_map]
      simpa using hsep.aeval_derivative_ne_zero (by simpa using hroot b :
        aeval (v b u) (P.map e) = 0)
    have hh : IsUnit (aeval (j u) (derivative P)) := by
      rw [aeval_algHom_apply j]
      exact IsLocalization.map_units S (⟨_, hne⟩ : q.primeCompl)
    apply hh.smul_eq_zero.mp
    rw [← D.map_aeval, aeval_algHom_apply j, hz, map_zero, map_zero]
  have hall (u : B) : D (j u) = 0 := by
    obtain ⟨n, hn⟩ := tilt (fun i ↦ v i t) (fun i ↦ v i u) ht
    have h := hd (u + n • t) (by simpa only [map_add, map_nsmul, nsmul_eq_mul, map_mul, map_natCast] using hn)
    simpa only [map_add, map_nsmul, hd t ht, smul_zero, add_zero] using h
  constructor
  suffices (⊤ : Submodule S Ω[S⁄A]) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun y ↦ this trivial
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  change D x = 0
  obtain ⟨⟨u,s⟩, hs⟩ := IsLocalization.surj q.primeCompl x
  change x * j s.val = j u at hs
  have h := congrArg D hs
  rw [D.leibniz, hall, hall, smul_zero, zero_add] at h
  exact (IsLocalization.map_units S s).smul_eq_zero.mp h

#print axioms unramified_of_many_values
end Q478.Discrepancy56

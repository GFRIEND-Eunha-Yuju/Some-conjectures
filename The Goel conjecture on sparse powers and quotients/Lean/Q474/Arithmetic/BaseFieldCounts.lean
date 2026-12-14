import Q474.Arithmetic.QuotientCounts

/-! The case of counts for the reduced factors over K itself.
No enlargement of the allowed set of places occurs. -/
namespace Q474.Arithmetic
open IsDedekindDomain MonoidAlgebra

variable {K A Γ : Type*} [Field K] [CommRing A] [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] [CommGroup Γ]

theorem branchExpansion_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → K) (hz : ∀ i, z i ≠ 0) : BranchExpansion z (fun _ => 1) z id := by
  refine ⟨fun _ => one_ne_zero, hz, fun i => ?_⟩
  rw [one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem quotient_from_base_counts (χ : Γ →* K)
    (S : Set (HeightOneSpectrum A)) (F G a u : MonoidAlgebra (Polynomial K) Γ)
    (c : Polynomial K) {l : ℕ} (p : Fin l → MonoidAlgebra (Polynomial K) Γ)
    (f g : Fin l → ℕ) (hu : IsUnit u)
    (hF : F = a * ∏ j, p j ^ f j)
    (hG : G = single (1 : Γ) c * (u * ∏ j, p j ^ g j))
    (M : ℕ)
    (hcount : ∀ m ≥ M, let ev := recurrenceEval χ m
      ev a ≠ 0 ∧ ev (single (1 : Γ) c * u) ≠ 0 ∧
        ∃ B : BranchCounts A K l, (∀ i, B.z i = ev (p i)) ∧ (∀ i, B.z i ≠ 0) ∧
          ∀ v ∈ B.V, v ∉ S ∧ (Counter.placeOrder v K).ord (ev a) = 0 ∧
            (Counter.placeOrder v K).ord (ev (single (1 : Γ) c * u)) = 0) :
    (∃ H : MonoidAlgebra (Polynomial K) Γ, ∀ m : ℕ,
      c.eval (m : K) * recurrenceEval χ m F = recurrenceEval χ m G * recurrenceEval χ m H) ∨
    (∀ m, recurrenceEval χ m G ≠ 0 →
      recurrenceEval χ m F / recurrenceEval χ m G ∈ S.integer K → m < M) := by
  refine quotient_from_counts χ (RingHom.id K) S F G a u c p f g hu hF hG M
    (id : Fin l → Fin l) Function.surjective_id ?_
  intro m hm
  obtain ⟨ha, hb, B, he, hn, hout⟩ := hcount m hm
  refine ⟨ha, hb, B, fun _ => 1, ?_, ?_⟩
  · change BranchExpansion (fun i => recurrenceEval χ m (p i)) _ _ _
    rw [← funext he]
    exact branchExpansion_self _ hn
  · intro v hv
    obtain ⟨hS, hva, hvb⟩ := hout v hv
    exact ⟨hS, hva, hvb, fun _ => (Counter.placeOrder v K).at_one⟩

end Q474.Arithmetic

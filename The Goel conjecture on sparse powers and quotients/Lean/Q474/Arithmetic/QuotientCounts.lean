import Q474.Arithmetic.FromCounts
import Q474.Arithmetic.ExternalRoots

/-! The quotient test with actual finite places and arbitrary additional roots. -/
namespace Q474.Arithmetic
open IsDedekindDomain MonoidAlgebra
variable {K E A Γ : Type*} [Field K] [Field E] [CommRing A]
  [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] [CommGroup Γ]

def outsideOrders (S : Set (HeightOneSpectrum A)) (w : FiniteOrder E) : Prop :=
  ∃ v : HeightOneSpectrum A, v ∉ S ∧ w = Counter.placeOrder v E

theorem quotient_from_counts (χ : Γ →* K) (σ : K →+* E)
    (S : Set (HeightOneSpectrum A))
    (F G a u : MonoidAlgebra (Polynomial K) Γ)
    (c : Polynomial K) {l n : ℕ} (p : Fin l → MonoidAlgebra (Polynomial K) Γ)
    (f g : Fin l → ℕ) (hu : IsUnit u)
    (hF : F = a * ∏ j, p j ^ f j)
    (hG : G = single (1 : Γ) c * (u * ∏ j, p j ^ g j))
    (M : ℕ) (owner : Fin n → Fin l) (ho : Function.Surjective owner)
    (hcount : ∀ m ≥ M,
      let ev := σ.comp (recurrenceEval χ m)
      ev a ≠ 0 ∧ ev (single (1 : Γ) c * u) ≠ 0 ∧
        ∃ (B : BranchCounts A E n) (t : Fin l → E),
          BranchExpansion (fun i => ev (p i)) t B.z owner ∧
            ∀ v ∈ B.V, v ∉ S ∧ (Counter.placeOrder v E).ord (ev a) = 0 ∧
              (Counter.placeOrder v E).ord (ev (single (1 : Γ) c * u)) = 0 ∧
              ∀ i, (Counter.placeOrder v E).ord (t i) = 0) :
    (∃ H : MonoidAlgebra (Polynomial K) Γ, ∀ m : ℕ,
      c.eval (m : K) * recurrenceEval χ m F = recurrenceEval χ m G * recurrenceEval χ m H) ∨
    (∀ m, recurrenceEval χ m G ≠ 0 →
      σ (recurrenceEval χ m F / recurrenceEval χ m G) ∈ S.integer E → m < M) := by
  refine recurrence_quotient_progression χ σ (outsideOrders S)
    (fun x => σ x ∈ S.integer E) ?_ F G a u c p f g hu hF hG M ?_
  · rintro x _ hx _ ⟨v, hv, rfl⟩
    exact Counter.placeOrder_nonneg_of_mem_integer hx v hv
  · intro m hm
    obtain ⟨ha, hb, B, t, he, hV⟩ := hcount m hm
    refine branch_isolation_quotient _ _ _ _ _ ha hb he ho B.isolated ?_
    intro v hv
    exact ⟨⟨v, (hV v hv).1, rfl⟩, (hV v hv).2⟩

theorem quotient_identity_decision [CharZero K] [NormalizedGCDMonoid (Polynomial K)]
    (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    (F G : MonoidAlgebra (Polynomial K) Γ) (hG : G ≠ 0) :
    ∃ D : MonoidAlgebra (Polynomial K) Γ,
      G = single (1 : Γ) (coefficientContent G) * D ∧
      (∀ c : Polynomial K, single (1 : Γ) c ∣ D → IsUnit c) ∧
      ∀ M : ℕ,
      (∃ H : MonoidAlgebra (Polynomial K) Kˣ, ∀ m : ℕ, M ≤ m →
        (coefficientContent G).eval (m : K) *
          recurrenceEval ((Units.coeHom K).comp χ) m F =
        recurrenceEval ((Units.coeHom K).comp χ) m G *
          recurrenceEval (Units.coeHom K) m H) ↔ D ∣ F := by
  obtain ⟨D, hD, hp⟩ := primitive_part hG
  exact ⟨D, hD, hp, fun M => content_quotient_tail_iff χ hχ F G D _
    (content_ne_zero hG) hD M⟩

end Q474.Arithmetic

import Q474.Geometry.UniformTorus
import Q474.Geometry.TorusPrimeDecision

open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section

theorem descent_by_prime :
    Can (ALL (C : Type*) [ERep C] (R : Type*) [CommRing R] [IsNoetherianRing R]
      (F : Type*) [Field F] (p : C → R) (_ : Function.Surjective p)
      (z : ℕ → R →+* F),
      enumerate C ⟶ₑ
      (INPUT s, getE (nodeRadical p s = ⊤)) ⟶ₑ
      (INPUT s c d, getE (splitsNode p s c d)) ⟶ₑ
      (INPUT s, getE (nodeRadical p s).IsPrime) ⟶ₑ
      (INPUT s, ALL (_ : nodeRadical p s ≠ ⊥) (_ : (nodeRadical p s).IsPrime),
        FIND t : C × ℕ, p t.1 ∉ nodeRadical p s ∧
          ∀ m, nodeHit p z s m → z m (p t.1) ≠ 0 → m ≤ t.2) ⟶ₑ
      INPUT s, ALL _ : nodeRadical p s ≠ ⊥,
      FIND u : ℕ, ∀ m, nodeHit p z s m → m ≤ u) := by
  eff_intro C _ R _ _ F _ p hp z enum empty split prime bound
  let _ : WellFoundedGT (Ideal R) := inferInstanceAs (WellFoundedGT (Submodule R R))
  eff_rec ih on s hn => OrderDual.toDual (nodeRadical p s)
  eff_cases htop : nodeRadical p s = ⊤
  · eff_apply empty s
    eff
  · eff_use 0
    · eff
    intro m hm
    have h1 := hm.radical (f := 1) (by rw [htop]; exact Submodule.mem_top)
    exact (one_ne_zero ((map_one _).symm.trans h1)).elim
  eff_cases hprime : (nodeRadical p s).IsPrime
  · eff_apply prime s
    eff
  · eff_obtain t ht := bound s hn hprime
    · eff
    have hd := nodeRadical_cons p s t.1 ht.1
    eff_obtain b hb := ih (t.1 :: s) (ne_bot_of_gt hd) hd
    · eff
    eff_use max t.2 b
    · eff
    intro m hm
    by_cases h : z m (p t.1) = 0
    · exact (hb m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_right _ _)
    exact (ht.2 m hm h).trans (le_max_left _ _)
  eff_obtain t ht : FIND t : C × C, splitsNode p s t.1 t.2
  · eff_search
    · obtain ⟨x, hx, y, hy, hxy⟩ := (Ideal.not_isPrime_iff.mp hprime).resolve_left htop
      obtain ⟨c, rfl⟩ := hp x
      obtain ⟨d, rfl⟩ := hp y
      exact ⟨(c,d),hx,hy,hxy⟩
    · eff
    eff_intro t
    eff_apply can_semi_of_decide
    eff_apply split s t.1 t.2 <;> eff
  have hd := nodeRadical_cons p s t.1 ht.1
  have hd' := nodeRadical_cons p s t.2 ht.2.1
  eff_obtain b hb := ih (t.1 :: s) (ne_bot_of_gt hd) hd
  · eff
  eff_obtain a ha := ih (t.2 :: s) (ne_bot_of_gt hd') hd'
  · eff
  eff_use max a b
  · eff
  intro m hm
  have hzero := hm.radical ht.2.2
  rw [map_mul] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · exact (hb m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_right _ _)
  · exact (ha m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_left _ _)

theorem torus_descent_by_prime :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K]
        (z : ℕ → AddMonoidAlgebra K (α → ℤ) →+* K),
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      (INPUT s, ALL (_ : nodeRadical (torusPresentation K α) s ≠ ⊥)
        (_ : (nodeRadical (torusPresentation K α) s).IsPrime),
        FIND t : MvPolynomial (Bool × α) K × ℕ,
          torusPresentation K α t.1 ∉ nodeRadical (torusPresentation K α) s ∧
          ∀ m, nodeHit (torusPresentation K α) z s m →
            z m (torusPresentation K α t.1) ≠ 0 → m ≤ t.2) ⟶ₑ
      INPUT s, ALL _ : nodeRadical (torusPresentation K α) s ≠ ⊥,
      FIND u : ℕ, ∀ m, nodeHit (torusPresentation K α) z s m → m ≤ u) := by
  eff_intro α K _ _ _ _ _ z data field a rel hgen ha hr bound
  have : IsNoetherianRing (AddMonoidAlgebra K (α → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing K _
  eff_obtain l hl := data eff_snd
  eff_apply descent_by_prime (MvPolynomial (Bool × α) K) (AddMonoidAlgebra K (α → ℤ)) K
    (torusPresentation K α) (torusPresentation_surjective K α) z
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × α) →₀ ℕ))
    eff
  · eff_intro s
    eff_apply effective_torus_node_empty α K s l hl <;> eff
  · eff_intro s c d
    unfold splitsNode
    eff_apply effective_torus_node_split α K s l c d hl <;> eff
  · eff_intro s
    eff_apply effective_torus_node_prime α K a rel s hgen ha hr <;> eff
  · eff

end
end Q474.Geometry

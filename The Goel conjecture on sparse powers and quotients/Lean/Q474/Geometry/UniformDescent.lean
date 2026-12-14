import Q474.Geometry.IdealDescent
import OAI.NumberTheory.Transcendence.Eff.Search

/-! Uniform recursion with the coefficient field, the set of variables, and
the representation of the equations all allowed to vary. -/

open OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry

noncomputable section

def splitsNode {C R : Type*} [CommRing R] (p : C → R) (s : List C) (c d : C) : Prop :=
  p c ∉ nodeRadical p s ∧ p d ∉ nodeRadical p s ∧ p c * p d ∈ nodeRadical p s

theorem uniform_descent :
    Can (ALL (C : Type*) [ERep C] (R : Type*) [CommRing R] [IsNoetherianRing R]
      (F : Type*) [Field F] (p : C → R) (_ : Function.Surjective p)
      (z : ℕ → R →+* F) (guard : List C → C → ℕ → Prop)
      (_ : ∀ s c b, guard s c b → p c ∉ nodeRadical p s ∧
        ∀ m, nodeHit p z s m → z m (p c) ≠ 0 → m ≤ b)
      (_ : ∀ s, nodeRadical p s ≠ ⊥ → (nodeRadical p s).IsPrime →
        ∃ c b, guard s c b),
      enumerate C ⟶ₑ
      (INPUT s, getE (nodeRadical p s = ⊤)) ⟶ₑ
      (INPUT s c d, getE (splitsNode p s c d)) ⟶ₑ
      (INPUT s c b, semi (guard s c b)) ⟶ₑ
      INPUT s, ALL _ : nodeRadical p s ≠ ⊥,
      FIND u : ℕ, ∀ m, nodeHit p z s m → m ≤ u) := by
  eff_intro C _ R _ _ F _ p hp z guard sound complete enum empty split guardTest
  let _ : WellFoundedGT (Ideal R) := inferInstanceAs (WellFoundedGT (Submodule R R))
  eff_rec ih on s hn => OrderDual.toDual (nodeRadical p s)
  eff_cases htop : nodeRadical p s = ⊤
  · eff_apply empty s
    eff
  · eff_use 0
    · eff
    · intro m hm
      have h1 := hm.radical (f := 1) (by rw [htop]; exact Submodule.mem_top)
      exact (one_ne_zero ((map_one _).symm.trans h1)).elim
  eff_obtain t ht : FIND t : C × C × ℕ, splitsNode p s t.1 t.2.1 ∨ guard s t.1 t.2.2
  · eff_search
    · by_cases hprime : (nodeRadical p s).IsPrime
      · obtain ⟨c, b, hc⟩ := complete s hn hprime
        exact ⟨(c, c, b), Or.inr hc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := (Ideal.not_isPrime_iff.mp hprime).resolve_left htop
      obtain ⟨c, rfl⟩ := hp x
      obtain ⟨d, rfl⟩ := hp y
      exact ⟨(c, d, 0), Or.inl ⟨hx, hy, hxy⟩⟩
    · eff
    · eff_intro t
      eff_apply can_semi_or
      · eff_apply can_semi_of_decide
        eff_apply split s t.1 t.2.1 <;> eff
      · eff_intro _
        eff_apply guardTest s t.1 t.2.2 <;> eff
  have hc : p t.1 ∉ nodeRadical p s :=
    ht.elim (fun hs => hs.1) (fun hg => (sound _ _ _ hg).1)
  have hd := nodeRadical_cons p s t.1 hc
  eff_obtain b hb := ih (t.1 :: s) (ne_bot_of_gt hd) hd
  · eff
  eff_cases hs : splitsNode p s t.1 t.2.1
  · eff_apply split s t.1 t.2.1 <;> eff
  · have hd' := nodeRadical_cons p s t.2.1 hs.2.1
    eff_obtain a ha := ih (t.2.1 :: s) (ne_bot_of_gt hd') hd'
    · eff
    eff_use max a b
    · eff
    · intro m hm
      have hzero := hm.radical hs.2.2
      rw [map_mul] at hzero
      rcases mul_eq_zero.mp hzero with h | h
      · exact (hb m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_right _ _)
      · exact (ha m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_left _ _)
  · eff_use max t.2.2 b
    · eff
    · intro m hm
      by_cases h : z m (p t.1) = 0
      · exact (hb m (by simpa [nodeHit] using And.intro h hm)).trans (le_max_right _ _)
      exact ((sound _ _ _ (ht.resolve_left hs)).2 m hm h).trans (le_max_left _ _)

end
end Q474.Geometry

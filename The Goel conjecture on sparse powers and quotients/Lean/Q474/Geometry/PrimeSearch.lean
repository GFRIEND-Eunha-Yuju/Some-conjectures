import Q474.Geometry.PrimeOrbitGraph
import Q474.Geometry.EffectiveGeometry
import Q474.Geometry.PrimeDescent

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

abbrev DisplayedMap (K : Type) [Field K] :=
  Σ X : DSch K, Σ Y : DSch K, Y.obj ⟶ X.obj

theorem displayedMap_exists {K : Type} [Field K]
    (P : ∀ X Y : SchFT K, (Y ⟶ X) → Prop) :
    (∃ z : DisplayedMap K, P z.1.obj z.2.1.obj z.2.2) ↔
      ∃ (X Y : SchFT K) (p : Y ⟶ X), P X Y p := by
  constructor
  · rintro ⟨⟨X,Y,p⟩,h⟩
    exact ⟨X.obj,Y.obj,p,h⟩
  · rintro ⟨X,Y,p,h⟩
    obtain ⟨U,rfl⟩ := DSch.surj X
    obtain ⟨V,rfl⟩ := DSch.surj Y
    exact ⟨⟨U,V,p⟩,h⟩

set_option maxHeartbeats 2400000 in
theorem prime_search :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (g : α → K) (s : List (MvPolynomial (Bool × Option α) K)),
      ALL (hg : ∀ i, g i ≠ 0) (P : ∀ X Y : SchFT K, (Y ⟶ X) → Prop)
        (_ : (∃ d b, timeTest s d b) ∨ ∃ (X Y : SchFT K) (p : Y ⟶ X), P X Y p),
      (ESCH K X Y, INPUT p : Y ⟶ X, semi (P X Y p)) ⟶ₑ
      (ESCH K X Y, INPUT p : Y ⟶ X, ALL _ : P X Y p,
        FIND t : MvPolynomial (Bool × Option α) K × ℕ,
          torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
          ∀ m, nodeHit (torusPresentation K (Option α))
            (fun n => torusEvaluation (orbitTuple g hg n)) s m →
            torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
            m ≤ t.2) ⟶ₑ
      FIND t : MvPolynomial (Bool × Option α) K × ℕ,
        torusPresentation K (Option α) t.1 ∉ nodeRadical (torusPresentation K (Option α)) s ∧
        ∀ m, nodeHit (torusPresentation K (Option α))
          (fun n => torusEvaluation (orbitTuple g hg n)) s m →
          torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) t.1) ≠ 0 →
          m ≤ t.2) := by
  eff_intro α K _ _ _ _ _ fd ek g s hg P cover test bound
  eff_have : enumerate (MvPolynomial (Bool × Option α) K)
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × Option α) →₀ ℕ))
    eff
  eff_have : enumerate (DisplayedMap K)
  · unfold DisplayedMap
    eff
  eff_have tst : INPUT t : MvPolynomial (Bool × Option α) K × ℕ, semi (timeTest s t.1 t.2)
  · eff_intro t
    eff_apply semi_timeTest α K s t.1 t.2 <;> eff
  eff_have geo : INPUT z : DisplayedMap K, semi (P z.1.obj z.2.1.obj z.2.2)
  · eff_intro z
    eff_apply test z.1.obj z.2.1.obj z.2.2 <;> eff
  eff_or ht : ∃ t : MvPolynomial (Bool × Option α) K × ℕ, timeTest s t.1 t.2 |
    he : ∃ z : DisplayedMap K, P z.1.obj z.2.1.obj z.2.2
  · rcases cover with ⟨d,b,h⟩ | h
    · exact Or.inl ⟨(d,b),h⟩
    · exact Or.inr ((displayedMap_exists P).mpr h)
  · eff_apply can_semi_exists <;> eff
  · eff_apply can_semi_exists <;> eff
  · eff_obtain t h := can_search _ _ ht
    · eff
    · eff
    eff_use t
    · eff
    exact timeTest.sound g hg h
  · eff_obtain z h := can_search _ _ he
    · eff
    · eff
    eff_apply bound z.1.obj z.2.1.obj z.2.2 h <;> eff

end
end Q474.Geometry

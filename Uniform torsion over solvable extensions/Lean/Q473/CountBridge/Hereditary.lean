import Q473.CountBridge.Problems

/-! # Subvarieties of the geometric fibres

The condition on a test variety is imposed after extending to an algebraically
closed field. Joint monicity of the two projections is exactly monicity of
the resulting map to the geometric fibre. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Q473.CountBridge

universe u

abbrev VarietyProperty := ∀ (L : Type u) [Field L], ∀ T : Scheme.{u}, (T ⟶ ptSpec L) → Prop

def JointlyMonic {T X S : Scheme.{u}} (j : T ⟶ X) (τ : T ⟶ S) : Prop :=
  ∀ {W : Scheme.{u}} (a b : W ⟶ T), a ≫ j = b ≫ j → a ≫ τ = b ≫ τ → a = b

variable {k : Type u} [Field k]

def Problem.goodFibers (P : Problem k) (good : VarietyProperty.{u}) : Prop :=
  ∀ (L : Type u) [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ P.B),
    Set.range b ⊆ P.parameters → ∀ (T : Scheme.{u}) (τ : T ⟶ ptSpec L),
    ∀ j : T ⟶ P.X, j ≫ P.x = τ ≫ b → Set.range j ⊆ P.locus →
    JointlyMonic j τ → good L T τ

variable {X B : Scheme.{u}} {x : X ⟶ B} {β : B ⟶ ptSpec k}
  {good : VarietyProperty.{u}}

theorem goodFibers_onParameters
    (h : (onParameters x β Set.univ).goodFibers good) (Z : Set B) :
    (onParameters x β Z).goodFibers good := by
  intro L _ _ b _
  exact h L b (Set.subset_univ _)

/-- A test variety over a fixed tuple still maps monomorphically to the
original geometric fibre by remembering only the last coordinate. -/
theorem goodFibers_onSlice
    (h : (onParameters x β Set.univ).goodFibers good)
    (n : ℕ) (Z : Set (power x (n+1))) : (onSlice x β n Z).goodFibers good := by
  dsimp only [Problem.goodFibers, onSlice, onParameters] at h ⊢
  intro L _ _ b _ T τ j hj _ hmono
  change j ≫ forget x n = τ ≫ b at hj
  refine h L (b ≫ base x n) (Set.subset_univ _) T τ
    (j ≫ last x n) ?_ (Set.subset_univ _) ?_
  · rw [Category.assoc, last_base, ← forget_base, ← Category.assoc, hj, Category.assoc]
  · intro W f g he ht
    apply hmono f g _ ht
    apply pullback.hom_ext (f := base x n) (g := x)
    · change (f ≫ j) ≫ forget x n = (g ≫ j) ≫ forget x n
      rw [Category.assoc, Category.assoc, hj, ← Category.assoc, ht, Category.assoc]
    · change (f ≫ j) ≫ last x n = (g ≫ j) ≫ last x n
      rw [Category.assoc, Category.assoc]
      exact he

/-- On an immersed piece of the original family, the geometric condition
descends along the given factorization of the structure map. -/
theorem goodFibers_of_piece {P : Problem k} (h : P.goodFibers good)
    (j : X ⟶ P.X) [Mono j] (a : B ⟶ P.B) (hj : j ≫ P.x = x ≫ a)
    (hx : Set.range j ⊆ P.locus) (ha : Set.range a ⊆ P.parameters) :
    (onParameters x β Set.univ).goodFibers good := by
  dsimp only [Problem.goodFibers, onParameters]
  intro L _ _ b _ T τ i hi _ hmono
  change i ≫ x = τ ≫ b at hi
  refine h L (b ≫ a) ?_ T τ (i ≫ j) ?_ ?_ ?_
  · rintro _ ⟨s,rfl⟩
    exact ha ⟨b s,rfl⟩
  · rw [Category.assoc, hj, ← Category.assoc, hi, Category.assoc]
  · rintro _ ⟨s,rfl⟩
    exact hx ⟨i s,rfl⟩
  · intro W f g he ht
    apply hmono f g _ ht
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc]
    exact he

end Q473.CountBridge

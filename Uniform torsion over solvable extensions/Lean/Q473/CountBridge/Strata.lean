import Q473.CountBridge.Branches

/-! # Noetherian shrinking, finite components and induction on both dimensions -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Q473.Height

namespace Q473.CountBridge
universe u
variable {k : Type u} [Field k]

noncomputable def Problem.place (P : Problem k) (b : P.parameter) : P.parameters :=
  ⟨b.val (Classical.arbitrary (ptSpec k)), b.property.2 ⟨_,rfl⟩⟩

/-- Finite stratification over a locally closed base, after shrinking.
Every piece maps into the original total space. Its base is finite over
an affine stratum of the original base. Only the existence of lifts is used. -/
structure Stratification (admissible : Problem k → Prop)
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) (P : Problem k)
    (r d : ℕ) (V : Set P.parameters) where
  N : ℕ
  pieces : Fin N → Branch admissible target r d
  j : ∀ i, (pieces i).X ⟶ P.X
  a : ∀ i, (pieces i).A ⟶ P.B
  mono : ∀ i, Mono (a i)
  liftsOver : ∀ i, j i ≫ P.x = (pieces i).x ≫ (pieces i).π ≫ a i
  ground : ∀ i, (pieces i).π ≫ a i ≫ P.β = (pieces i).β
  baseCover : ∀ b : P.parameter, P.place b ∈ V → ∀ i,
    ∃ t : ptSpec k ⟶ (pieces i).A, t ≫ a i = b.val
  cover : ∀ b : P.parameter, P.place b ∈ V → ∀ p : P.points b,
    ∃ i, ∃ q : ptSpec k ⟶ (pieces i).X, q ≫ j i = p.val.val

variable {admissible : Problem k → Prop}
variable {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop}
variable {P : Problem k} {r d : ℕ} {V : Set P.parameters}

theorem Stratification.bound (F : Stratification admissible target P r d V)
    (lang : LangFor target) (ih : LowerBounds admissible r d) :
    UniformBoundOn P.place P.points V := by
  classical
  obtain ⟨N, hN⟩ := bound_by_branches F.pieces lang ih
  refine ⟨N, ?_⟩
  intro b hb
  choose t ht using F.baseCover b hb
  let image : (Σ i, (F.pieces i).lifts (t i)) → (ptSpec k ⟶ P.X) :=
    fun u => u.2.val ≫ F.j u.1
  have lifts (p : P.points b) :
      ∃ u : Σ i, (F.pieces i).lifts (t i), image u = p.val.val := by
    obtain ⟨i, q, hq⟩ := F.cover b hb p
    haveI := F.mono i
    have h : q ≫ (F.pieces i).x ≫ (F.pieces i).π ≫ F.a i = b.val := by
      rw [← F.liftsOver, ← Category.assoc, hq, p.val.property]
    have h₁ : q ≫ (F.pieces i).x ≫ (F.pieces i).π = t i := by
      apply (cancel_mono (F.a i)).mp
      rw [Category.assoc, Category.assoc, ht, h]
    have h₂ : q ≫ (F.pieces i).x ≫ (F.pieces i).β = 𝟙 _ := by
      rw [← F.ground]
      simpa only [Category.assoc] using
        (congrArg (fun f : ptSpec k ⟶ P.B => f ≫ P.β) h).trans b.property.1
    exact ⟨⟨i, q, h₁, h₂⟩, hq⟩
  choose u hu using lifts
  apply (hN t).of_injective u
  intro p q h
  exact Subtype.ext (Subtype.ext ((hu p).symm.trans ((congrArg image h).trans (hu q))))

/-- The geometric inputs do not include cardinality bounds on any family. -/
def HasStratifications (admissible : Problem k → Prop)
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) : Prop :=
  ∀ P : Problem k, admissible P → NoetherianSpace P.parameters ∧
    ∀ r d, P.rankBelow r d →
    ∀ Z : Set P.parameters, IsClosed Z → IsIrreducible Z →
    ∃ U : Set P.parameters, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      Nonempty (Stratification admissible target P r d (Z ∩ U))

theorem bounded_by_stratifications
    (geometry : HasStratifications admissible target) (lang : LangFor target) :
    ∀ r d : ℕ, ∀ P : Problem k, admissible P → P.rankBelow r d → P.Bounded := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r lowerFiber =>
    intro d
    induction d using Nat.strong_induction_on with
    | ind d lowerBase =>
      intro P ha hr
      have ih : LowerBounds admissible r d := by
        rintro a b (h | ⟨rfl,h⟩)
        · exact lowerFiber a h b
        · exact lowerBase b h
      haveI := (geometry P ha).1
      apply uniformBound_of_shrink P.place P.points
      intro Z hZ hi
      obtain ⟨U, ho, hne, ⟨F⟩⟩ := (geometry P ha).2 r d hr Z hZ hi
      exact ⟨U, ho, hne, F.bound lang ih⟩

end Q473.CountBridge

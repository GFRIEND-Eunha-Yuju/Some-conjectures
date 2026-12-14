import Q476.CurveProjection

/-! Lifting the specified geometric point and projecting all branches. -/

namespace Q476.CurveGeometricLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A C X : Scheme.{u}}

/-- Base change to the specified point. A closed point of the nonempty
fiber is rational over the algebraically closed field. -/
theorem lift_point (ν : C ⟶ A) [LocallyOfFiniteType ν]
    (surj : Function.Surjective ν) (a : Spec (.of K) ⟶ A) :
    ∃ Q : Spec (.of K) ⟶ C, Q ≫ ν = a := by
  have : AlgebraicGeometry.Surjective ν := ⟨surj⟩
  obtain ⟨z, _⟩ := (pullback.snd ν a).surjective (IsLocalRing.closedPoint K)
  have : JacobsonSpace ↥(pullback ν a : Scheme.{u}) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd ν a)
  obtain ⟨q, _, hq⟩ := nonempty_inter_closedPoints
    (Z := (Set.univ : Set ↥(pullback ν a : Scheme.{u}))) ⟨z, trivial⟩ isClosed_univ.isLocallyClosed
  have closed : IsClosed ({q} : Set ↥(pullback ν a : Scheme.{u})) := hq
  refine ⟨pointOfClosedPoint (pullback.snd ν a) q closed ≫ pullback.fst ν a, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact (congrArg (fun m : Spec (.of K) ⟶ Spec (.of K) => m ≫ a)
    (pointOfClosedPoint_comp (pullback.snd ν a) q closed)).trans (Category.id_comp a)

/-- For schemes over K, lifting an actual K-section produces a K-section. -/
theorem lift_section (ν : C ⟶ A) [LocallyOfFiniteType ν]
    (surj : Function.Surjective ν) (sC : C ⟶ Spec (.of K)) (sA : A ⟶ Spec (.of K))
    (base : ν ≫ sA = sC) (a : Spec (.of K) ⟶ A) (ha : a ≫ sA = 𝟙 _) :
    ∃ Q : Spec (.of K) ⟶ C, Q ≫ ν = a ∧ Q ≫ sC = 𝟙 _ := by
  obtain ⟨Q, hQ⟩ := lift_point ν surj a
  exact ⟨Q, hQ, by rw [← base, ← Category.assoc, hQ, ha]⟩

/-- On a fixed geometric model, evaluation on the unique point of Spec K
embeds K-sections in the underlying space used by closed-set finiteness. -/
noncomputable def sectionEmbedding (sC : C ⟶ Spec (.of K)) [LocallyOfFiniteType sC] :
    {q : Spec (.of K) ⟶ C // q ≫ sC = 𝟙 _} ↪ C where
  toFun q := q.val (IsLocalRing.closedPoint K)
  inj' := by
    intro q r eq
    exact Subtype.ext (AlgebraicGeometry.ext_of_apply_closedPoint_eq sC q.property r.property eq)

/-- The values of every lift agree on the entire discrete orbit, including
through singularities. The equality holds as morphisms from Spec K. -/
theorem orbit_on_every_branch {V : X.Opens} {step : V.toScheme ⟶ X}
    {ν : C ⟶ A} [LocallyOfFiniteType ν] {ι : A ⟶ X} {j : ℕ}
    (block : CurveProjection.Block V step (ν ≫ ι) j)
    (surj : Function.Surjective ν)
    (g : (Spec (.of K) ⟶ X) → Option (Spec (.of K) ⟶ X))
    (legal : ∀ z p, g z = some p → ∃ w : Spec (.of K) ⟶ V.toScheme,
      w ≫ V.ι = z ∧ w ≫ step = p)
    (x : ℕ → (Spec (.of K) ⟶ X)) (hx : ∀ m, g (x m) = some (x (m + 1)))
    (a : Spec (.of K) ⟶ A) (i : ℕ) (atStart : a ≫ ι = x i) :
    (∃ Q : Spec (.of K) ⟶ C, Q ≫ ν = a) ∧
      ∀ Q : Spec (.of K) ⟶ C, Q ≫ ν = a → ∀ n r : ℕ, r ≤ j →
        x (i + j * n + r) = ((fun z : Spec (.of K) ⟶ C => z ≫ block.u)^[n] Q) ≫ block.π r := by
  refine ⟨lift_point ν surj a, ?_⟩
  intro Q hQ n r hr
  have start : Q ≫ block.π 0 = x i := by
    rw [block.start, ← Category.assoc, hQ, atStart]
  exact (block.projection g legal).project hx start n hr

end Q476.CurveGeometricLift

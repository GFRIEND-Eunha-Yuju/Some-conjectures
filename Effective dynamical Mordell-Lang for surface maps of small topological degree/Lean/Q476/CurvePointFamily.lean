import Q476.CurveGeometricLift
import Q476.CurveRealization
import Q476.CurveProjectedList

/-! Arithmetic point families in a geometric normalization.
The encoded family can be smaller than the full set of geometric points.
Only points in the family are passed to the finite-target solver. -/

namespace Q476.CurvePointFamily

open AlgebraicGeometry CategoryTheory Q476.Algo

universe u v w

variable {K : Type u} [Field K] {C X : Scheme.{u}} {V : X.Opens}
  {step : V.toScheme ⟶ X} {ν : C ⟶ X} {j : ℕ} {P : Type v} {Y : Type w}

/-- The representation preserves the actual successful steps, all projections
through time j, and the return on the normalization. -/
structure Family (sC : C ⟶ Spec (.of K)) (block : CurveProjection.Block V step ν j)
    (g : P → Option P) (u : Y → Y) (π : ℕ → Y → P) where
  surface : P ↪ (Spec (.of K) ⟶ X)
  curve : Y ↪ {q : Spec (.of K) ⟶ C // q ≫ sC = 𝟙 _}
  legal : ∀ a b, g a = some b → ∃ t : Spec (.of K) ⟶ V.toScheme,
    t ≫ V.ι = surface a ∧ t ≫ step = surface b
  project : ∀ r ≤ j, ∀ z, surface (π r z) = (curve z).val ≫ block.π r
  returns : ∀ z, (curve (u z)).val = (curve z).val ≫ block.u

variable {sC : C ⟶ Spec (.of K)} {block : CurveProjection.Block V step ν j}
  {g : P → Option P} {u : Y → Y} {π : ℕ → Y → P}

theorem Family.projection (F : Family sC block g u π) :
    CurveLift.ProjectionData g u π j := by
  refine ⟨block.positive, ?_, ?_⟩
  · intro z
    apply F.surface.injective
    rw [F.project j le_rfl, F.project 0 (Nat.zero_le j), block.returns,
      block.start, F.returns, Category.assoc]
  · intro r hr z p hp
    obtain ⟨t, input, output⟩ := F.legal _ _ hp
    rw [F.project r hr.le] at input
    apply F.surface.injective
    rw [F.project (r + 1) hr]
    exact output.symm.trans (CurveProjection.agree_on_points V step _ _
      (block.agrees r hr) (F.curve z).val t input)

theorem Family.start (F : Family sC block g u π) {Q : Y} {a : P}
    (lift : (F.curve Q).val ≫ ν = F.surface a) : π 0 Q = a := by
  apply F.surface.injective
  rw [F.project 0 (Nat.zero_le j), block.start, lift]

variable [IsAlgClosed K] [LocallyOfFiniteType sC]

noncomputable def Family.points (F : Family sC block g u π) : Y ↪ C :=
  F.curve.trans (CurveGeometricLift.sectionEmbedding sC)

theorem Family.compatible (F : Family sC block g u π) {hit : P → Bool} {target : Set X}
    (test : ∀ p, hit p = true ↔ F.surface p (IsLocalRing.closedPoint K) ∈ target)
    (r : ℕ) (hr : r < j) (z : Y) :
    hit (π r z) = true ↔ block.π r (F.points z) ∈ target := by
  rw [test, F.project r hr.le]
  rfl

variable [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsNoetherian C]
  {x : ℕ → P} {hit : P → Bool} {i : ℕ}

/-- The model-based presentation used by the surface search. -/
noncomputable def Family.toPresentation [DecidableEq Y] (F : Family sC block g u π)
    (dim : topologicalKrullDim C ≤ 1) (Q : Y)
    (lift : (F.curve Q).val ≫ ν = F.surface (x i))
    (orbit : ∀ n, g (x n) = some (x (n + 1)))
    (target : Set X) (closed : IsClosed target)
    (test : ∀ p, hit p = true ↔ F.surface p (IsLocalRing.closedPoint K) ∈ target)
    (genericTest : ∀ r, Decidable (block.π r (genericPoint C) ∈ target))
    (classify : ∀ r < j, Set.Finite {z | hit (π r z) = true} →
      CurveModels.Model u Q (fun z => hit (π r z))) :
    CurveRealization.Presentation.{v,w,u} x hit i j where
  Y := Y
  equality := inferInstance
  g := g
  u := u
  π := π
  Q := Q
  projection := F.projection
  orbit := orbit
  start := F.start lift
  C := C
  S := X
  integral := inferInstance
  noetherian := inferInstance
  dim := dim
  points := F.points
  maps := block.π
  V := target
  closed := closed
  compatible := F.compatible test
  genericTest := genericTest
  classify := classify

/-- Direct data for arbitrary finite-target solvers. Geometric point
evaluation and the finiteness arguments occur only in proofs. -/
def Family.toData (F : Family sC block g u π)
    (dim : topologicalKrullDim C ≤ 1) (Q : Y)
    (lift : (F.curve Q).val ≫ ν = F.surface (x i))
    (orbit : ∀ n, g (x n) = some (x (n + 1)))
    (target : Set X) (closed : IsClosed target)
    (test : ∀ p, hit p = true ↔ F.surface p (IsLocalRing.closedPoint K) ∈ target)
    (whole : ℕ → Bool)
    (genericTest : ∀ r < j, whole r = true ↔ block.π r (genericPoint C) ∈ target)
    (solveFinite : ∀ r < j, Set.Finite {z | hit (π r z) = true} →
      {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (π r (u^[n] Q)) = true}) :
    CurveReduction.Data.{v,w} x hit i j where
  Y := Y
  g := g
  u := u
  π := π
  Q := Q
  projection := F.projection
  orbit := orbit
  start := F.start lift
  whole := whole
  allHit := by
    intro r hr passes z
    exact (F.compatible test r hr z).mpr
      (CurveNormalization.all_of_generic (block.π r) closed
        ((genericTest r hr).mp passes) (F.points z))
  proper := by
    intro r hr fails
    have misses : block.π r (genericPoint C) ∉ target :=
      fun h => fails ((genericTest r hr).mpr h)
    have finite := CurveNormalization.finite_of_not_generic dim (block.π r) closed misses
    exact (finite.preimage_embedding F.points).subset fun z hz =>
      (F.compatible test r hr z).mp hz
  solveFinite := solveFinite

/-- Adapter for the high-genus projection solver, including extra candidates
coming from other points of a finite fiber. -/
def projectedAnswer [DecidableEq Y] (u : Y → Y) (Q : Y) (hit : Y → Bool)
    (targets : Finset Y) (members : ∀ y, y ∈ targets ↔ hit y = true)
    (projected : List (ℕ × ℕ))
    (complete : ∀ n, hit (u^[n] Q) = true → Covers projected n)
    (fiberBound : ∃ T : Set Y, T.Finite ∧ ∀ n, Covers projected n → u^[n] Q ∈ T) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (u^[n] Q) = true} := by
  let result := CurveProjectedList.solve u Q targets projected
    (fun n h => complete n ((members _).mp h)) fiberBound
  exact ⟨result.val, fun n => (result.property n).trans (members _)⟩

end Q476.CurvePointFamily

import Q476.CurveSchemeNormalization
import Q476.CurveFiniteDimension
import Q476.CurvePeriodicKernel

/-! A periodic-curve certificate on the original surface yields a finite
normalization and a block of morphisms with dominant return. -/

namespace Q476.CurveNormalizedBlock

open AlgebraicGeometry CategoryTheory

universe u

variable {A C X : Scheme.{u}}

/-- A finite map with a lift of the generic point is onto. -/
theorem onto [AlgebraicGeometry.IsIntegral A] (ν : C ⟶ A) [AlgebraicGeometry.IsFinite ν]
    (σ : Spec A.functionField ⟶ C)
    (section_eq : σ ≫ ν = A.fromSpecStalk (genericPoint A)) :
    Function.Surjective ν := by
  have : IsDominant (σ ≫ ν) := by
    rw [section_eq]
    exact CurvePeriodicKernel.generic_dominant A
  have : IsDominant ν := IsDominant.of_comp σ ν
  have closed : IsClosed (Set.range ν) := by
    simpa only [Set.image_univ] using ν.isClosedMap _ isClosed_univ
  rw [← Set.range_eq_univ, ← closed.closure_eq]
  exact ν.denseRange.closure_range

variable {k : Type u} [Field k] [CharZero k]

set_option backward.isDefEq.respectTransparency false in
/-- The only orbit conditions are on the finite segment ending at j.
The kernel equality is checked on the original curve, before normalization. -/
theorem exists_normalized_block [AlgebraicGeometry.IsIntegral A]
    (sX : X ⟶ Spec (.of k)) [IsProper sX]
    (ι : A ⟶ X) [IsClosedImmersion ι] (dim : topologicalKrullDim A ≤ 1)
    (V : X.Opens) (step : V.toScheme ⟶ X) (ground : step ≫ sX = V.ι ≫ sX)
    (j : ℕ) (positive : 0 < j)
    (orbit : ℕ → (Spec A.functionField ⟶ X))
    (start : orbit 0 = A.fromSpecStalk (genericPoint A) ≫ ι)
    (legalStep : ∀ r < j, ∃ w : Spec A.functionField ⟶ V.toScheme,
      w ≫ V.ι = orbit r ∧ w ≫ step = orbit (r + 1))
    (period : ι.ker = (orbit j).ker) :
    ∃ (N : Scheme.{u}) (ν : N ⟶ A) (block : CurveProjection.Block V step (ν ≫ ι) j),
      AlgebraicGeometry.IsIntegral N ∧ AlgebraicGeometry.IsNoetherian N ∧
      AlgebraicGeometry.IsFinite ν ∧ Function.Surjective ν ∧ topologicalKrullDim N ≤ 1 ∧
      (∀ z : N, IsIntegrallyClosed (N.presheaf.stalk z)) ∧
      IsDominant block.u ∧ block.u ≫ (ν ≫ ι) ≫ sX = (ν ≫ ι) ≫ sX ∧
      ∀ r, block.π r ≫ sX = (ν ≫ ι) ≫ sX := by
  obtain ⟨N, ν, σ, integral, finite, dominant, section_eq, normal⟩ :=
    CurveSchemeNormalization.exists_normalization (ι ≫ sX)
  have localN : IsLocallyNoetherian N :=
    LocallyOfFiniteType.isLocallyNoetherian ((ν ≫ ι) ≫ sX)
  have compactN : CompactSpace N :=
    QuasiCompact.compactSpace_of_compactSpace ((ν ≫ ι) ≫ sX)
  have noeth : AlgebraicGeometry.IsNoetherian N := { }
  have dimN : topologicalKrullDim N ≤ 1 :=
    (CurveSchemeNormalization.topological_dimension_le ν).trans dim
  have orderDim : Order.krullDim N ≤ 1 := by
    rw [← CurveSchemeNormalization.dimension_eq N]
    exact dimN
  have base (r : ℕ) (hr : r ≤ j) :
      orbit r ≫ sX = A.fromSpecStalk (genericPoint A) ≫ ι ≫ sX := by
    induction r with
    | zero => rw [start, Category.assoc]
    | succ r ih =>
      obtain ⟨w, hin, hout⟩ := legalStep r hr
      rw [← hout, Category.assoc, ground, ← Category.assoc, hin]
      exact ih (Nat.le_of_lt hr)
  have steps (r : ℕ) (hr : r < j) : ∃ w : Spec A.functionField ⟶ V.toScheme,
      w ≫ V.ι = orbit (min r j) ∧ w ≫ step = orbit (min (r + 1) j) := by
    rw [min_eq_left hr.le, min_eq_left (show r + 1 ≤ j from hr)]
    exact legalStep r hr
  have : AlgebraicGeometry.IsNoetherian (Spec A.functionField) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of (A.functionField : Type u))))
  obtain ⟨block, dom, baseReturn, projections⟩ := CurvePeriodicKernel.periodic_block
    ((ν ≫ ι) ≫ sX) sX orderDim normal V step ν ι rfl σ section_eq j positive
    (fun r => orbit (min r j)) (fun r => base _ (min_le_right r j))
    (by simpa using start) steps (by simpa using period)
  exact ⟨N, ν, block, integral, noeth, finite, onto ν σ section_eq, dimN, normal,
    dom, baseReturn, projections⟩

/-- A branch exists over the selected start, and every branch projects
to the prescribed legal orbit, including at later singular points. -/
theorem orbit_on_every_branch {V : X.Opens} {step : V.toScheme ⟶ X}
    {ν : C ⟶ A} {ι : A ⟶ X} {j : ℕ}
    (block : CurveProjection.Block V step (ν ≫ ι) j)
    (surj : Function.Surjective ν) (g : X → Option X)
    (legal : ∀ z p, g z = some p → ∃ h : z ∈ V, step ⟨z, h⟩ = p)
    (x : ℕ → X) (hx : ∀ m, g (x m) = some (x (m + 1)))
    (a : A) (i : ℕ) (atStart : ι a = x i) :
    (∃ Q : C, ν Q = a) ∧ ∀ Q : C, ν Q = a → ∀ n r : ℕ, r ≤ j →
      x (i + j * n + r) = block.π r ((fun z : C => block.u z)^[n] Q) := by
  refine ⟨surj a, ?_⟩
  intro Q hQ n r hr
  have start : block.π 0 Q = x i := by
    rw [block.start, Scheme.Hom.comp_apply, hQ, atStart]
  exact (block.schemeProjection g legal).project hx start n hr

end Q476.CurveNormalizedBlock

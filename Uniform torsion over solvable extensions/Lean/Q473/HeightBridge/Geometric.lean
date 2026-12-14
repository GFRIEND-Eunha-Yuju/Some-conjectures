import Q473.HeightBridge.Coordinates
import Q473.HeightBridge.IntegralCharts
import Q473.HeightBridge.Relative
import Q473.HeightBridge.Arithmetic
import Q473.HeightBridge.Residue

open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Countable F]
    [Algebra.EssFiniteType ℚ F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

/-- Evaluate local functions by residue maps, extract the constants at
the exceptional places and apply the relative theorem to the constant tower. -/
theorem not_dense_of_integral_atlas
    (data : ∀ K : Type, [Field K] → [NumberField K] → FieldPlaces K)
    (external : Atlas.RelativeJacobianBound (fun K _ _ => (data K).jacobianData))
    (x : P → D → k) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (sections : D → F) (scale : F) (f : A → I → F) (J : A → F) (m : ℕ)
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j)))
    {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X]
    (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (northcott : ∀ r : ℝ, {p | (∑ᶠ u, (data k).weight u *
      Real.log (peak ((data k).abv u) (x p))) ≤ r}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (bad : F → Set X) (closed : ∀ z, IsClosed (bad z)) (proper : ∀ z, bad z ≠ Set.univ)
    (regular : ∀ z p, point p ∉ bad z → z ∈ R p)
    (forms : ∀ z, HasHomogeneousPresentation x (residueEval R φ z) (fun p => point p ∉ bad z))
    (hw : ∀ u, 0 ≤ (data k).weight u) (hm : 0 < m)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k,
      (data k).abv u (y+z) ≤ max ((data k).abv u y) ((data k).abv u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, (data k).abv u z = 1)
    (hprod : ∀ z : k, z ≠ 0 →
      (∑ᶠ u, (data k).weight u * Real.log ((data k).abv u z)) = 0)
    (hx : ∀ p, x p ≠ 0) (hj : ∀ a, J a ≠ 0) (hf : ∀ a j, f a j ≠ 0)
    (hje : ∀ p, point p ∈ U → ∀ a, J a ∈ R p ∧ (J a)⁻¹ ∈ R p)
    (hfe : ∀ p, point p ∈ U → ∀ a j, f a j ∈ R p ∧ (f a j)⁻¹ ∈ R p)
    (hscale : scale ≠ 0) (hc : ∀ p, point p ∈ U → scale ∈ R p ∧ scale⁻¹ ∈ R p)
    (hsections : ∀ p, point p ∈ U → ∀ j,
      sections j ∈ R p ∧ residueEval R φ (sections j) p = x p j)
    (B : Finset (data k).Place)
    (model : ∀ u, u ∉ B → IntegralChartModel (fun p => point p ∈ U)
      ((data k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval R φ (f a i) p)
      (fun p a j => residueEval R φ (scale * sections j / J a ^ m) p))
    (Y : ↥B → Type*) [∀ u, TopologicalSpace (Y u)]
    (s : ∀ u, Set (Y u)) (hs : ∀ u, IsCompact (s u))
    (lift : ∀ u, P → Y u) (hlift : ∀ u p, point p ∈ U → lift u p ∈ s u)
    (valid : ∀ u, Y u → A → Prop) (ext : ∀ u, Y u → A → D → ℝ)
    (hlocal : ∀ u, ∀ z ∈ s u, ∃ a, (∀ᶠ y in 𝓝 z, valid u y a) ∧
      ∀ j, ContinuousAt (fun y => ext u y a j) z)
    (hagrees : ∀ u p, point p ∈ U → ∀ a, valid u (lift u p) a →
      ∀ j, (data k).abv u.val (residueEval R φ (scale * sections j / J a ^ m) p)
        = ext u (lift u p) a j) :
    ¬ DenseRange point := by
  classical
  let v := (data k).abv
  let w := (data k).weight
  let step := (data k).step
  let ev := residueEval R φ
  let g (j : D) := scale * sections j
  obtain ⟨C, b, hC, hb, good, bounds⟩ := exists_integral_regular_bounds B
    (fun p => point p ∈ U) (fun u => (v u).toMonoidWithZeroHom)
    (fun p a i => ev (f a i) p) (fun p a j => ev (g j / J a ^ m) p)
    (fun u => unitPenalty (v u) (step u)) step
    (fun u t h => unitPenalty_of_units _ _ _ h)
    (by
      intro u t h
      unfold unitPenalty
      exact if_neg (not_forall.mpr h))
    model Y s hs lift hlift valid ext hlocal hagrees
  refine not_dense_of_coordinates v w step (data k).cost x ev g (ev scale)
    f J m B C b basis determinant ?_ point closedPoint northcott hU hne bad closed
    proper (residueEval_regular R φ point bad regular) forms hw hm hv hu hprod hx hj hf
    ?_ ?_ ?_ ?_ hC hb good bounds
  · intro S
    exact Atlas.relativeInput_of_varying (fun K _ _ => (data K).jacobianData)
      (coordinateAtlas v w step (data k).cost x ev g (ev scale) f J m S B C b)
      rfl rfl rfl rfl rfl external
  · intro p hp a
    exact residueEval_ne_zero R φ (hj a) (hje p hp a).1 (hje p hp a).2
  · intro p hp a i
    exact residueEval_ne_zero R φ (hf a i) (hfe p hp a i).1 (hfe p hp a i).2
  · intro p hp
    exact residueEval_ne_zero R φ hscale (hc p hp).1 (hc p hp).2
  · intro p hp j
    exact (residueEval_mul R φ (hc p hp).1 (hsections p hp j).1).trans
      (congrArg (fun t => ev scale p * t) (hsections p hp j).2)

end Q473.Height

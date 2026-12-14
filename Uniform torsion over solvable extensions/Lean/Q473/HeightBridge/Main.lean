import Q473.HeightBridge.Geometric
import Q473.HeightBridge.FunctionField
import Q473.HeightBridge.Frames
import Q473.HeightBridge.Big

open Filter Module
open scoped Topology

namespace Q473.Height

variable {P F k A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

/-- Given an affine model, differentials of local coordinates, the two
section growth bounds and spreading data, the varying-field Jacobian
inequality rules out a dense set of rational points. -/
theorem not_dense_of_big
    (affine : Type) [CommRing affine] [Algebra k affine] [Algebra.FiniteType k affine]
    [Algebra affine F] [IsFractionRing affine F] [Algebra k F] [IsScalarTower k affine F]
    (data : ∀ K : Type, [Field K] → [NumberField K] → FieldPlaces K)
    (external : Atlas.RelativeJacobianBound (fun K _ _ => (data K).jacobianData))
    (x : P → D → k) (R : P → Subring F) (φ : ∀ p, R p →+* k)
    (sections : D → F) (f : A → I → F) (J : A → F)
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
    (hv : ∀ᶠ u in cofinite, ∀ y z : k,
      (data k).abv u (y+z) ≤ max ((data k).abv u y) ((data k).abv u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, (data k).abv u z = 1)
    (hprod : ∀ z : k, z ≠ 0 →
      (∑ᶠ u, (data k).weight u * Real.log ((data k).abv u z)) = 0)
    (hx : ∀ p, x p ≠ 0)
    (hsections : ∀ p, point p ∈ U → ∀ j,
      sections j ∈ R p ∧ residueEval R φ (sections j) p = x p j)
    (frame : A → Basis I F Ω[F⁄ℚ])
    (differentials : ∀ a i, KaehlerDifferential.D ℚ F (f a i) = frame a i)
    (V W T : ℕ → Type)
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)] [∀ m, FiniteDimensional k (W m)]
    [∀ m, AddCommGroup (T m)] [∀ m, Module k (T m)]
    (incl : ∀ m, T m →ₗ[k] V m) (restrict : ∀ m, V m →ₗ[k] W m)
    (exactness : ∀ m, LinearMap.range (incl m) = LinearMap.ker (restrict m))
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k (V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (W m) : ℝ) ≤ C * (m : ℝ) ^ n)
    (scale : ∀ m, T m →ₗ[k] F) (injective : ∀ m, Function.Injective (scale m))
    (B : ∀ m, T m → Finset (data k).Place)
    (model : ∀ m t u, u ∉ B m t → IntegralChartModel (fun p => point p ∈ U)
      ((data k).abv u).toMonoidWithZeroHom
      (fun p a i => residueEval R φ (f a i) p)
      (fun p a j => residueEval R φ (scale m t * sections j / J a ^ m) p))
    (Y : (data k).Place → Type*) [∀ u, TopologicalSpace (Y u)]
    (s : ∀ u, Set (Y u)) (hs : ∀ u, IsCompact (s u))
    (lift : ∀ u, P → Y u) (hlift : ∀ u p, point p ∈ U → lift u p ∈ s u)
    (valid : ∀ u, Y u → A → Prop)
    (ext : ∀ m, T m → ∀ u, Y u → A → D → ℝ)
    (hlocal : ∀ m t u, ∀ z ∈ s u, ∃ a, (∀ᶠ y in 𝓝 z, valid u y a) ∧
      ∀ j, ContinuousAt (fun y => ext m t u y a j) z)
    (hagrees : ∀ m t u p, point p ∈ U → ∀ a, valid u (lift u p) a →
      ∀ j, (data k).abv u (residueEval R φ (scale m t * sections j / J a ^ m) p)
        = ext m t u (lift u p) a j) :
    ¬ DenseRange point := by
  classical
  letI : Countable F := functionField_countable k affine F
  letI : Algebra.EssFiniteType ℚ F := functionField_essFiniteType k affine F
  obtain ⟨m, hm, t, ht, _, _⟩ := twisted_section_of_growth V W T incl restrict
    exactness n hc big hyperplane
  have ht' : scale m t ≠ 0 := by
    intro h
    exact ht (injective m (h.trans (map_zero (scale m)).symm))
  have hf (a : A) (i : I) : f a i ≠ 0 := by
    intro h
    apply (frame a).ne_zero i
    rw [← differentials, h, map_zero]
  have hj (a : A) : J a ≠ 0 := by
    rw [determinant]
    simpa only [map_zero, add_zero] using
      dlog_frame_det basis (frame a) (f a) (differentials a) (fun _ => 0)
  let functions : Set F := insert (scale m t)
    (Set.range J ∪ Set.range (fun ai : A × I => f ai.1 ai.2))
  have hfin : functions.Finite :=
    ((Set.finite_range J).union (Set.finite_range (fun ai : A × I => f ai.1 ai.2))).insert _
  obtain ⟨O, ho, hnonempty, hsub, havoid⟩ := exists_open_avoiding_finite
    hU hne bad closed proper (hfin.union (hfin.image (fun z => z⁻¹)))
  have hreg (p : P) (hp : point p ∈ O) (z : F) (hz : z ∈ functions) :
      z ∈ R p ∧ z⁻¹ ∈ R p :=
    ⟨regular z p (havoid _ hp z (.inl hz)),
     regular _ p (havoid _ hp _ (.inr ⟨z, hz, rfl⟩))⟩
  refine not_dense_of_integral_atlas data external x R φ sections (scale m t) f J m
    basis determinant point closedPoint northcott ho hnonempty bad closed proper regular forms
    (data k).weight_nonneg hm hv hu hprod hx hj hf ?_ ?_ ht' ?_
    (fun p hp => hsections p (hsub hp)) (B m t) ?_
    (fun u => Y u.val) (fun u => s u.val) (fun u => hs u.val)
    (fun u => lift u.val) (fun u p hp => hlift u.val p (hsub hp))
    (fun u => valid u.val) (fun u => ext m t u.val)
    (fun u => hlocal m t u.val) (fun u p hp => hagrees m t u.val p (hsub hp))
  · exact fun p hp a => hreg p hp (J a)
      (Set.mem_insert_of_mem _ (.inl ⟨a, rfl⟩))
  · exact fun p hp a i => hreg p hp (f a i)
      (Set.mem_insert_of_mem _ (.inr ⟨(a,i), rfl⟩))
  · exact fun p hp => hreg p hp _ (Set.mem_insert _ _)
  · intro u h
    let M := model m t u h
    exact ⟨M.special, M.reducePoint, M.chart, M.cover, M.integers, M.bounded,
      fun p hp => M.units p (hsub hp), fun p hp => M.ratios p (hsub hp)⟩

end Q473.Height

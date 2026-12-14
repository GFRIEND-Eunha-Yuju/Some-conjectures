import Q473.Height.Transfer
import Q473.HeightBridge.Support
import Q473.HeightBridge.Presentation

open Filter Module

namespace Q473.Height

variable {P F k V A I D : Type} [Field F] [CharZero F] [Countable F]
    [Field k] [NumberField k] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    [Fintype D] [Nonempty D]

noncomputable def coordinateAtlas (v : V → AbsoluteValue k ℝ) (w step : V → ℝ)
    (cost : ℝ → ℝ) (x : P → D → k) (ev : F → P → k)
    (g : D → F) (c : P → k) (f : A → I → F) (J : A → F) (m : ℕ)
    (S : P → Finset V) (B : Finset V) (C b : V → ℝ) :
    Atlas P F k V A I D where
  eval := ev
  jac := J
  unitFn := f
  coord := g
  power := m
  abv u := (v u).toMonoidWithZeroHom
  penalty u := unitPenalty (v u) (step u)
  weight := w
  maxNorm p u := peak (v u) (fun j => ev (g j) p)
  projectiveLog p u := Real.log (peak (v u) (x p))
  scaleLog p u := Real.log (v u (c p))
  places := S
  bad := B
  ratioBound := C
  penaltyBound := b
  scalarHeight z := ∑ᶠ u, w u * Real.log (max 1 (v u z))
  cost := cost

theorem not_dense_of_coordinates
    (v : V → AbsoluteValue k ℝ) (w step : V → ℝ) (cost : ℝ → ℝ)
    (x : P → D → k) (ev : F → P → k) (g : D → F) (c : P → k)
    (f : A → I → F) (J : A → F) (m : ℕ)
    (B : Finset V) (C b : V → ℝ)
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j)))
    (external : ∀ S, (coordinateAtlas v w step cost x ev g c f J m S B C b).RelativeInput)
    {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X]
    (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (northcott : ∀ r : ℝ, {p | (∑ᶠ u, w u * Real.log (peak (v u) (x p))) ≤ r}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (bad : F → Set X) (closed : ∀ z, IsClosed (bad z)) (proper : ∀ z, bad z ≠ Set.univ)
    (regular : RegularEval (fun z p => point p ∉ bad z) ev)
    (forms : ∀ z, HasHomogeneousPresentation x (ev z) (fun p => point p ∉ bad z))
    (hw : ∀ u, 0 ≤ w u) (hm : 0 < m)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y+z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (hprod : ∀ z : k, z ≠ 0 → (∑ᶠ u, w u * Real.log (v u z)) = 0)
    (hx : ∀ p, x p ≠ 0) (hj : ∀ a, J a ≠ 0) (hf : ∀ a j, f a j ≠ 0)
    (hje : ∀ p, point p ∈ U → ∀ a, ev (J a) p ≠ 0)
    (hfe : ∀ p, point p ∈ U → ∀ a j, ev (f a j) p ≠ 0)
    (hc : ∀ p, point p ∈ U → c p ≠ 0)
    (hg : ∀ p, point p ∈ U → ∀ j, ev (g j) p = c p * x p j)
    (hC : ∀ u, 1 ≤ C u) (hb : ∀ u, 0 ≤ b u)
    (good : ∀ u, u ∉ B → C u = 1 ∧ b u = 0)
    (bounds : ∀ p, point p ∈ U → ∀ u, ∃ a,
      unitPenalty (v u) (step u) (fun j => ev (f a j) p) ≤ b u ∧
      ∀ j, v u (ev (g j / J a ^ m) p) ≤ C u) :
    ¬ DenseRange point := by
  classical
  have hxx (p : P) : ∃ j, x p j ≠ 0 := by
    by_contra! h
    exact hx p (funext h)
  have hgg (p : P) (hp : point p ∈ U) : (fun j => ev (g j) p) ≠ 0 := by
    obtain ⟨j, hjx⟩ := hxx p
    intro he
    exact mul_ne_zero (hc p hp) hjx ((hg p hp j).symm.trans (congrFun he j))
  choose support hs using fun p : {p // point p ∈ U} =>
    exists_height_support v hu (fun j => ev (g j) p.val) (x p.val)
      (fun a => ev (J a) p.val) (fun a j => ev (f a j) p.val) step
      (hgg p.val p.property) (hx p.val) (hje p.val p.property) (hfe p.val p.property)
  let S (p : P) := if h : point p ∈ U then support ⟨p,h⟩ else ∅
  let atlas := coordinateAtlas v w step cost x ev g c f J m S B C b
  have facts : atlas.LocalFacts (fun p => point p ∈ U) := by
    refine ⟨hm, hj, hf, fun u z hz => (v u).pos_iff.mpr hz, hw, hC, hb, good,
      fun p hp u => peak_pos (v u) (hgg p hp),
      fun p _ u => peak_attained (v u) (fun j => ev (g j) p), bounds,
      ?_, fun p hp => hprod (c p) (hc p hp), ?_⟩
    · intro p hp u
      change Real.log (peak (v u) (fun j => ev (g j) p)) =
        Real.log (v u (c p)) + Real.log (peak (v u) (x p))
      rw [funext (hg p hp), peak_mul, Real.log_mul
        ((v u).pos_iff.mpr (hc p hp)).ne' (peak_pos (v u) (hx p)).ne']
    · intro p hp u hu'
      apply hs ⟨p,hp⟩ u
      change u ∉ S p at hu'
      simpa only [S, dif_pos hp] using hu'
  refine atlas.not_dense_of_relative point closedPoint northcott hU hne facts basis
    determinant (external S) bad closed proper regular ?_
  intro z
  apply Classical.choice
  refine homogeneousHeightData_of_presentation x v (fun p u => peak (v u) (x p))
    w hxx ?_ hv hu hprod (ev z) (fun p => point p ∉ bad z) (forms z)
  intro p u
  obtain ⟨j, he⟩ := peak_attained (v u) (x p)
  refine ⟨⟨j, he.symm⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact le_peak (v u) (x p) i

end Q473.Height

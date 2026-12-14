import Q474.Geometry.TorusVolume
import Q474.Geometry.GraphHyperplane
import Q474.Geometry.Interior
import Q474.Geometry.BiratCoordinates

/-! The same nonzero logarithmic volume detects both kinds of exceptional
divisor. Inside the torus its unit locus is étale over the base. At a
boundary divisor in the unit locus every graph equation is a unit. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry logCotangent

namespace Q474.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {K : Type} [Field K] [CharZero K] {n : ℕ}

set_option maxHeartbeats 2300000 in
theorem controlled_volume [CompactSpace Y] [QuasiSeparatedSpace Y]
    {π : X ⟶ Sp K} {p : Y ⟶ X} (hb : Birat p)
    (h : SmoothN π n) {T : Set X} (k : SNCN (p ≫ π) (p ⁻¹' Tᶜ) n)
    (f : Fin n → X.Raw) (hf : ∀ i, X.RegOn T (f i))
    (hu : ∀ i x, x ∈ T → IsUnit (f i x)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    let F := fun j => Y.atGen (p.rawMap (f j))
    ∃ s : Y.Raw, (logCotangent (p ≫ π) (p ⁻¹' Tᶜ)).detLine.Reg s ∧
      Y.atGen s ≠ 0 ∧ ∀ y : Y, IsUnit (s y) →
        (p y ∈ T → p.EtaleAt y) ∧
        (p y ∉ T → (IsLocalRing.maximalIdeal (Y.Os y)).IsPrincipal →
          ∀ (S : Finset (Fin n → ℤ)) (φ : Y ⟶ PSpace ↥S) (c : (Fin n → ℤ) → K),
            (∀ i ∈ S, c i ≠ 0) →
            (∀ i e : ↥S,
              Y.atGen (φ.rawMap (PSpace.X i)) * (∏ j, F j ^ e.val j) =
              Y.atGen (φ.rawMap (PSpace.X e)) * (∏ j, F j ^ i.val j)) →
            IsUnit (graphHyperplane (p ≫ π) φ (fun i => c i.val) y)) := by
  let _ := π.spFn.toAlgebra
  let _ := (p ≫ π).spFn.toAlgebra
  intro hgen F
  obtain ⟨hf', hu', hg', _⟩ := biratCoordinates π p hb f hf hu hgen
  let B := p ⁻¹' Tᶜ
  let g := fun i => p.rawMap (f i)
  have hr : ∀ i, Y.RegOn Bᶜ (g i) := by
    simpa only [B, g, Set.preimage_compl, compl_compl] using hf'
  have hr' : ∀ i y, y ∉ B → IsUnit (g i y) := fun i y hy => hu' i y (not_not.mp hy)
  obtain ⟨s, hs, hn, hvol⟩ := exists_torus_volume k g hr hr' hg'
  refine ⟨s, hs, hn, ?_⟩
  intro y hy
  obtain ⟨a, b, hd, hne, eq⟩ := exists_boundary_ratios k y g hr hr'
  have ha : ∀ j, Y.toFn y (α B y (a j)) ≠ 0 := by
    intro j hj
    apply hne j
    rw [eq j, hj, zero_div]
  rw [hvol y a b ha hd eq] at hy
  constructor
  · intro ht
    refine etaleAt_of_unit_log_ratios h k (y := y) (fun he => he ht) a b
      (fun i => f i (p y)) ?_ (fun i => hu i _ ht) hy
    intro i
    apply Y.toFn_injective y
    rw [map_mul]
    change _ = Y.toFn y (g i y) * _
    rw [(hf' i y ht).toFn]
    exact ((eq_div_iff (hd i)).mp (eq i)).symm
  · intro ht hp S φ c hc he
    exact graphHyperplane_unit k y ht a b hd hy F hne eq S φ c hc he

end Q474.Geometry

import Mathlib
import Q476.GeomReturnGraph
import Q476.GeomCurveEventual

/-! Choice of one tensor power on the entire inverse image of the bad locus.
The number of coordinates and the degree bound determine both the length
of the orbit segment and the twist. -/

namespace Q476.GeomInverse

open GeomReturnGraph GeomCurveKernel GeomArithmeticBridge

universe u v

variable {L : Type*} [Field L] {d : ℕ}

/-- One curve component of the graph obtained on the legal locus.
The two Hilbert slopes are the degrees of the two projections. -/
structure Component (d Δ b : ℕ) (L : Type*) [Field L] where
  Z : Type u
  topology : TopologicalSpace Z
  X : Type v
  chart : X → Z
  x : Z → Fin d → L
  y : Z → Fin d → L
  pivotIndex : Fin d
  pivot : ∀ u, y (chart u) pivotIndex ≠ 0
  dense : letI := topology
          DenseRange chart
  hx : ∀ z, x z ≠ 0
  hy : ∀ z, y z ≠ 0
  distinct : ∀ z w : Z, w ≠ z →
    (∃ i j, x z i * x w j ≠ x z j * x w i) ∨
    (∃ i j, y z i * y w j ≠ y z j * y w i)
  irreducible : letI := topology
                IsPreirreducible (Set.univ : Set Z)
  closed : letI := topology
           ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => Fin d) ⊕ Fin d) L,
             ∀ i j : ℕ, GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) r ![i] j →
             IsClosed {z | MvPolynomial.eval
               (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x z] (y z)) r = 0}
  first : ℕ
  second : ℕ
  first_positive : 1 ≤ first
  second_bound : second ≤ b ^ (GeomReturnGraph.length d Δ) * Δ
  hilbert : ∃ (c : ℝ) (N : ℕ), ∀ i j : ℕ, N ≤ i → N ≤ j →
    (Module.finrank L (GeomGraded.values (D := fun _ : Fin 1 => Fin d)
      (fun u => ![x (chart u)]) (y ∘ chart) ![i] j) : ℝ) =
      first * (i : ℝ) + second * (j : ℝ) + c

variable {Δ b : ℕ}

theorem Component.data_for (C : Component d Δ b L) (B : ℕ)
    (pos : 0 < B) (gap : (d-1) * (1+1) * C.second < B * C.first + C.second) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : GeomArithmeticBridge.Vector L d 1,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
          (p j) m ![B]) ∧
        (∀ z i j, vector p ![C.x z] (C.y z) i * C.y z j ^ (m * (1+1)) =
          vector p ![C.x z] (C.y z) j * C.y z i ^ (m * (1+1))) ∧
        {z | vector p ![C.x z] (C.y z) = 0}.Finite := by
  letI := C.topology
  obtain ⟨c, N, hN⟩ := C.hilbert
  have gap' : (Fintype.card (Fin d) - 1) * (1+1) * C.second <
      B * C.first + C.second := by
    simpa only [Fintype.card_fin] using gap
  have degree (m : ℕ) :
      (fun i : Fin 1 => m * ![B] i) = ![m * B] := by
    funext i
    fin_cases i
    rfl
  refine GeomCurveEventual.eventual_data C.chart (fun z => ![C.x z]) C.y C.pivotIndex
    C.pivot B 1 C.first C.second gap' c c ?_ ?_
    C.dense pos C.hx C.hy C.distinct C.irreducible ?_
  · refine ⟨N, ?_⟩
    intro m hm
    have hp : N ≤ m * B := hm.trans (Nat.le_mul_of_pos_right _ pos)
    have hq : N ≤ m + m * (1+1) := hm.trans (Nat.le_add_right _ _)
    unfold pairDimension
    rw [degree m]
    simp only [Function.comp_def]
    have hform := hN (m * B) m hp hm
    have hsecond := hN (m * B) (m + m * (1+1)) hp hq
    simp only [Function.comp_def] at hform hsecond
    rw [hform, hsecond]
    push_cast
    constructor <;> ring
  · intro m p hp
    rw [degree] at hp
    exact C.closed p _ _ hp
  · intro m p hp
    rw [degree] at hp
    exact C.closed p _ _ hp

theorem Component.data (C : Component d Δ b L) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : GeomArithmeticBridge.Vector L d 1,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
          (p j) m ![slope d Δ b]) ∧
        (∀ z i j, vector p ![C.x z] (C.y z) i * C.y z j ^ (m * (1+1)) =
          vector p ![C.x z] (C.y z) j * C.y z i ^ (m * (1+1))) ∧
        {z | vector p ![C.x z] (C.y z) = 0}.Finite :=
  C.data_for (slope d Δ b) (Nat.succ_pos _)
    (dimension_gap d Δ b C.first C.second C.first_positive C.second_bound)

/-- The isolated pairs are included even if the return graph has no
curve component. The chosen tensor power is independent of the point. -/
theorem common_certificate {T : Type*} [Fintype T] (C : T → Component d Δ b L)
    (isolated : Set ((Fin d → L) × (Fin d → L))) (hfinite : isolated.Finite) :
    ∃ (m : ℕ) (P : T → GeomArithmeticBridge.Vector L d 1)
      (exceptional : Set ((Fin d → L) × (Fin d → L))),
      0 < m ∧
      (∀ t j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
        (P t j) m ![slope d Δ b]) ∧
      exceptional.Finite ∧ isolated ⊆ exceptional ∧
      ∀ t z, ((C t).x z, (C t).y z) ∉ exceptional →
        Valid (P t) m ((C t).x z) ((C t).y z) :=
  common_degree (fun t => (C t).Z) (fun t => (C t).x) (fun t => (C t).y)
    (slope d Δ b) (fun t => (C t).data) isolated hfinite

end Q476.GeomInverse

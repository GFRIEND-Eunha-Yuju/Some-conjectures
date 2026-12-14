import Q473.Division.SimpleImage
import Q473.Division.ClosedField
import Q473.Division.KernelComponent
import Q473.Division.SimpleDimension
import Q473.Division.SimpleProjection
import Q473.Division.SmoothSurjection
import Q473.Division.IsogenyDescent
import Q473.Division.WeilIsogeny

/-! Multiplication quasi-inverses of homomorphisms over an algebraically
closed field of characteristic zero. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {B C : AbelianVariety k}

theorem simple_closed_subset (A : AbelianVariety k) (hA : SimpleOverClosure A)
    (S : AddSubgroup (A.sections (CMBasePoint k))) (Z : Set A.obj.left)
    (hS : S ≠ ⊥) (hz : IsClosed Z) (hc : _root_.IsConnected Z)
    (hs : ∀ x : A.sections (CMBasePoint k), rationalSupport A x ∈ Z ↔ x ∈ S) :
    Z = Set.univ := by
  obtain ⟨D,j,hj,hz',hs'⟩ := closedFieldSubgroup A S Z hz hc hs
  have hj' : j.app (CMBasePoint k) ≠ 0 := by
    intro h
    apply hS
    rw [← hs', h]
    ext x
    simp
  have := simple_subgroup_surjective hA j hj'
  rw [← hz']
  exact (isogenyMap j).left.surjective.range_eq

theorem simple_finite_kernel (hB : SimpleOverClosure B) (f : GroundMap B C)
    (hf : f.app (CMBasePoint k) ≠ 0) : Finite (f.app (CMBasePoint k)).ker := by
  by_contra h
  obtain ⟨S,Z,hS,hz,hc,hn,hs⟩ := infinite_kernel_subgroup f hf (not_finite_iff_infinite.mp h)
  exact hn (simple_closed_subset B hB S Z hS hz hc hs)

theorem simple_points_surjective (hC : SimpleOverClosure C) (f : GroundMap B C)
    (hf : f.app (CMBasePoint k) ≠ 0) : Function.Surjective (f.app (CMBasePoint k)) := by
  have := abelian_irreducible B
  have := isogenyMap_proper f
  have hS : (f.app (CMBasePoint k)).range ≠ ⊥ := by
    intro e
    apply hf
    apply AddMonoidHom.ext
    intro x
    have h : f.app (CMBasePoint k) x ∈ (f.app (CMBasePoint k)).range := ⟨x,rfl⟩
    rw [e] at h
    exact h
  have he := simple_closed_subset C hC _ _ hS (isogenyMap f).left.isClosedMap.isClosed_range
    (isConnected_range (isogenyMap f).left.continuous) (rationalSupport_range f)
  intro y
  apply (rationalSupport_range f y).mp
  rw [he]
  trivial

/-- The cardinality of the geometric kernel kills every fibre difference.
Smooth descent realizes the resulting quotient map as an algebraic homomorphism. -/
theorem quasiInverse_of_points (f : GroundMap B C) (hs : Function.Surjective (f.app (CMBasePoint k)))
    [Finite (f.app (CMBasePoint k)).ker] :
    ∃ (n : ℕ) (r : GroundMap C B), 0 < n ∧ r.comp f = GroundMap.times B n := by
  have := surjective_of_points f hs
  have := abelian_irreducible B
  have := abelian_irreducible C
  have := smooth_surjective_map f
  obtain ⟨r,hr⟩ := pointwise_quasi_inverse (f.app (CMBasePoint k)) hs
  let n := Nat.card (f.app (CMBasePoint k)).ker
  obtain ⟨u,hu⟩ := descend_isogeny f (GroundMap.times B n) hs r hr
  exact ⟨n,u,Nat.card_pos,hu⟩

theorem simpleQuasiInverse (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    SimpleQuasiInverse k := by
  intro B C hB hC f hf
  have := simple_finite_kernel hB f hf
  exact quasiInverse_of_points f (simple_points_surjective hC f hf)

end Q473.Division

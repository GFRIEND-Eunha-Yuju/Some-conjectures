import Q474.Geometry.TorusWordGraph
import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section
variable {K α : Type} [Field K] [Fintype α] {X Y : Scheme.{0}} {π : X ⟶ Sp K}
    (b : ProjectiveEmbedding π) (T : X.Opens)
    (hT : ∀ x, x ∈ T ↔ ∀ t, IsUnit (b.j.rawMap (PSpace.X (b.index t)) x))

include hT in
theorem quotient_unit_open {A : Type} [CommRing A] [IsLocalRing A]
    (x : X.pt A) (u : Fin b.n → A) (hu : b.Rep x u) :
    x.support ∈ T ↔ ∀ t, IsUnit (u t) := by
  rw [hT]
  refine forall_congr' fun t => ?_
  rw [← hu.inChart_iff, ← PSpace.isUnit_eval_X, Scheme.pt.eval_pt,
    Scheme.pt.eval_def, isUnit_map_iff]

include hT in
theorem quotient_orbit_open [CharZero K] (k : Fin b.n)
    (g : α → K) (hg : ∀ i, g i ≠ 0) (w : Fin b.n → Option α → ℤ)
    (m : ℕ) (hm : 0 < m) (x : X.pt K) (hx : x.support ∈ (b.patch k).U)
    (hv : ∀ j, (b.patch k).ev x j =
      ((m : K) ^ (w j none).toNat / (m : K) ^ (-w j none).toNat) *
        (∏ l, g l ^ w j (some l)) ^ m) :
    x.support ∈ T := by
  apply (quotient_unit_open b T hT x _ (ProjectiveEmbedding.rep_patch hx)).mpr
  intro t
  erw [hv t, isUnit_iff_ne_zero]
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)))

end
end Q474.Geometry


import PositiveFamilyDimension

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {S Y : Scheme.{0}} {p : Y ⟶ S} [Smooth p] [IrreducibleSpace Y]
  {F K : Type} [Field F] [Field K] {X Z : Scheme.{0}}
  {π : X ⟶ Sp F} {ρ : Z ⟶ Sp K} {b : X ⟶ Y} {c : Z ⟶ Y}
  {f : Sp F ⟶ S} {g : Sp K ⟶ S}

theorem component_dimension [IsIntegral X] [Smooth π] [Smooth ρ]
    (sx : IsPullback b π p f) (sz : IsPullback c ρ p g)
    (U : Z.Opens) [IsIntegral U.toScheme] :
    topologicalKrullDim X = topologicalKrullDim U.toScheme := by
  let x : X := Classical.ofNonempty
  let z : U.toScheme := Classical.ofNonempty
  obtain ⟨n, hn⟩ := constRdim p
  rw [← π.rdim_eq_dim x, ← (U.ι ≫ ρ).rdim_eq_dim z,
    Scheme.Hom.rdim_comp U.ι ρ z, U.ι.rdim_of_etale z, zero_add,
    Scheme.Hom.rdim_baseChange sx, Scheme.Hom.rdim_baseChange sz,
    hn (b x), hn (c (U.ι z))]

#print axioms component_dimension
end Positive

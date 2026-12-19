import PositiveTargetBase

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {S Y : Scheme.{0}} {p : Y ⟶ S} [Smooth p] [IrreducibleSpace Y]
  {F K : Type} [Field F] [Field K] {X Z : Scheme.{0}}
  {π : X ⟶ Sp F} {ρ : Z ⟶ Sp K} {b : X ⟶ Y} {c : Z ⟶ Y}
  {f : Sp F ⟶ S} {g : Sp K ⟶ S}

theorem family_dimension [IsIntegral X] [Smooth π] [IsIntegral Z] [Smooth ρ]
    (sx : IsPullback b π p f) (sz : IsPullback c ρ p g) :
    topologicalKrullDim X = topologicalKrullDim Z := by
  let x : X := Classical.ofNonempty
  let z : Z := Classical.ofNonempty
  obtain ⟨n,hn⟩ := constRdim p
  rw [← π.rdim_eq_dim x, ← ρ.rdim_eq_dim z, Scheme.Hom.rdim_baseChange sx,
    Scheme.Hom.rdim_baseChange sz, hn (b x), hn (c z)]

theorem family_big {A : Type} [CommRing A] {σ : A →+* F} {q : Y ⟶ Sp A}
    [IsProjective q] [Smooth q] [IrreducibleSpace X] [Smooth π]
    (sx : IsPullback b π q (Sp.map σ)) (hσ : σ.Flat) (hb : Big (canonical π)) :
    Big (canonical q) :=
  ((canonical_baseChange sx (constRdim q)).big_iff.mp hb).of_flat sx hσ

#print axioms family_dimension
#print axioms family_big
end Positive

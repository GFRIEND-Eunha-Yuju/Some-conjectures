import Q473.DepthBridge.GroundMap

/-! Two ordinary product constructions and the change of algebraic closure. -/
noncomputable section
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge Q473.Main
variable {K : Type} [Field K]

structure BaseChangePoints (A : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) where
  variety : AbelianVariety ↥F
  dim : variety.dim = A.dim
  points : variety.Points ≃+ A.Points
  galois : ∀ z : Field.absoluteGaloisGroup ↥F, ∃ w ∈ F.fixingSubgroup,
    ∀ x, points (z • x) = (show Gal K from w) • points x
  geometric : ∀ t : ↥(geometricEndRing variety),
    points.toAddMonoidHom.comp (t.val.comp points.symm.toAddMonoidHom) ∈ geometricEndRing A

structure FinitePower (A : AbelianVariety K) (r : ℕ) where
  variety : AbelianVariety K
  dim : variety.dim = r * A.dim
  points : variety.Points ≃+ (Fin r → A.Points)
  inc : Fin r → GroundMap A variety
  proj : Fin r → GroundMap variety A
  inc_apply : ∀ j x, points ((inc j).pts x) = Pi.single j x
  proj_apply : ∀ i z, (proj i).pts z = points z i

structure BinaryProduct (A B : AbelianVariety K) where
  variety : AbelianVariety K
  dim : variety.dim = A.dim + B.dim
  points : variety.Points ≃+ (A.Points × B.Points)
  inl : GroundMap A variety
  inr : GroundMap B variety
  fst : GroundMap variety A
  snd : GroundMap variety B
  inl_apply : ∀ x, points (inl.pts x) = (x,0)
  inr_apply : ∀ y, points (inr.pts y) = (0,y)
  fst_apply : ∀ z, fst.pts z = (points z).1
  snd_apply : ∀ z, snd.pts z = (points z).2

structure ProductGeometry : Prop where
  base : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
      Nonempty (BaseChangePoints A F)
  power : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (r : ℕ),
    0 < r → Nonempty (FinitePower A r)
  prod : ∀ {K : Type} [Field K] [NumberField K] (A B : AbelianVariety K),
    Nonempty (BinaryProduct A B)

end Q473.DepthBridge

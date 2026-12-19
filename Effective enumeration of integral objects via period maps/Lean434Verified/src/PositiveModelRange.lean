import PositiveDominantRange
import PositiveFlatComplex
import PositiveDenseFamily
import OAI.NumberTheory.Transcendence.Geo.Point.Cart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

theorem model_range {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
    {X Y : SFT (Sp A)} {Xc Yc : SchFT ℂ}
    {x : SFT.Cart (Sp.map A.val.toRingHom) Xc X}
    {y : SFT.Cart (Sp.map A.val.toRingHom) Yc Y}
    {g : X ⟶ Y} {gc : Xc ⟶ Yc} (h : x.Comm y gc g)
    [IsDominant gc.hom] [IsIntegral Yc.X] [Smooth Y.π] :
    ∃ U : Y.X.Opens, (U : Set Y.X).Nonempty ∧ (U : Set Y.X) ⊆ Set.range g.hom := by
  have hb := dominant_complex A
  have : IrreducibleSpace Y.X := dense_family y.pb
  have : IsDominant y.hom := by
    constructor
    change Dense (Set.range y.hom)
    have hr : Set.range y.hom = Y.π ⁻¹' Set.range (Sp.map A.val.toRingHom) := by
      rw [← Scheme.Pullback.range_snd, ← y.pb.flip.isoPullback_inv_snd]
      change Set.range y.hom = Set.range (y.hom ∘ y.pb.flip.isoPullback.inv)
      exact (y.pb.flip.isoPullback.inv.surjective.range_comp y.hom).symm
    rw [hr]
    exact (show Dense (Set.range (Sp.map A.val.toRingHom)) from hb.denseRange).preimage
      Y.π.isOpenMap
  have : IsDominant (x.hom ≫ g.hom) := by
    rw [← h.eq]
    infer_instance
  have : IsDominant g.hom := IsDominant.of_comp x.hom g.hom
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing qbar A
  have : AlgebraicGeometry.IsNoetherian (Sp A) := by
    change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of A))
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have : LocallyOfFinitePresentation g.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact dominant_range g.hom

#print axioms model_range
end Positive

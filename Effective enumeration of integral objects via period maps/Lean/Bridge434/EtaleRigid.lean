import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.ResidueField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace Q478.External

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem etale_rigid {X Y : Scheme.{0}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f]
    {D : Type} [CommRing D] [IsLocalRing D]
    (u v : Spec (CommRingCat.of D) ⟶ X) (h : u ≫ f = v ≫ f)
    (he : Spec.map (CommRingCat.ofHom (residue D)) ≫ u =
      Spec.map (CommRingCat.ofHom (residue D)) ≫ v) : u = v := by
  let r := Spec.map (CommRingCat.ofHom (residue D))
  let g := pullback.lift u v h
  have hg : r ≫ g = (r ≫ u) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp [g]
    · simpa only [g, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id] using (show r ≫ v = r ≫ u from he.symm)
  have hm : g (closedPoint D) ∈ Set.range (pullback.diagonal f) := by
    let z := closedPoint (ResidueField D)
    have hr : r z = closedPoint D := PrimeSpectrum.comap_residue D z
    rw [← hr]
    exact ⟨(r ≫ u) z, congrArg (fun a => a z) hg.symm⟩
  have hrange : Set.range g ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨z, rfl⟩
    exact ((specializes_closedPoint z).map g.continuous).mem_open
      (pullback.diagonal f).opensRange.2 hm
  have hl := IsOpenImmersion.lift_fac (pullback.diagonal f) g hrange
  calc
    u = g ≫ pullback.fst f f := (pullback.lift_fst _ _ _).symm
    _ = g ≫ pullback.snd f f := by rw [← hl, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    _ = v := pullback.lift_snd _ _ _

#print axioms etale_rigid
end Q478.External

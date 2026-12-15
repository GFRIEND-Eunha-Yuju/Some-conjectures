import PositiveSpreadPoint
import PositiveBigFiber
import PositiveFamilyDimension
import PositiveOpenDominant

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

theorem special_component_point {A : Type} [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    {Y : Scheme.{0}} [IrreducibleSpace Y] (p : Y ⟶ Sp A) [Smooth p]
    (hb : Big (canonical p)) (U : Y.Opens) (hu : (U : Set Y).Nonempty) :
    ∃ z : Sp qbar ⟶ Sp A, z ≫ Sp.map (algebraMap qbar A) = 𝟙 _ ∧
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp qbar} [Smooth ρ],
      IsPullback c ρ p z →
        ∃ x : Z, c x ∈ U ∧ ∀ W : Z.Opens, x ∈ W → IsClosedImmersion W.ι → Big (canonical (W.ι ≫ ρ)) := by
  obtain ⟨V,⟨v⟩,hv⟩ := big_fiber hb
  have hi := nonempty_preirreducible_inter U.isOpen V.isOpen hu ⟨v.val,v.property⟩
  obtain ⟨z,hz,y,⟨hy,hy'⟩,he⟩ := spread_point A _
    (p.isOpenMap _ (U.isOpen.inter V.isOpen)) (hi.image p)
  refine ⟨z,hz,?_⟩
  intro Z c ρ hρ sq
  have hr : Set.range c = p ⁻¹' Set.range z := by
    rw [← Scheme.Pullback.range_snd, ← sq.flip.isoPullback_inv_snd]
    change Set.range c = Set.range (c ∘ sq.flip.isoPullback.inv)
    exact (sq.flip.isoPullback.inv.surjective.range_comp c).symm
  have hm : y ∈ Set.range c := by rw [hr]; exact ⟨default,he.symm⟩
  obtain ⟨x,rfl⟩ := hm
  have : IsAffineHom c := MorphismProperty.of_isPullback sq.flip (by infer_instance)
  refine ⟨x,hy,?_⟩
  intro W hw hW
  have hbc : Big ((W.ι ≫ c).lineMap (canonical p)) :=
    hv (W.ι ≫ c) ⟨⟨⟨x,hw⟩,hy'⟩⟩
  have eq := canonical_baseChange sq (constRdim p)
  have eq' := canonical_precomp W.ι ((constRdim p).baseChange sq)
  apply eq'.big_iff.mpr
  apply (eq.pull W.ι).big_iff.mpr
  simpa only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] using hbc

#print axioms special_component_point
end Positive

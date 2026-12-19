import TestOrbit49Product
import AtlasDiagonal
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Orbit descent in actual local rings

Each arrow specifies a local ideal at its target by transport from the
source. Only its value at the target matters. On a composable pair, pull
back once more to the pair scheme; faithful flatness cancels the projection.
No freeness, closed-point enumeration or trivialisation of the groupoid. -/
open AlgebraicGeometry CategoryTheory Limits Set Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z S : Scheme.{0}}

theorem map_inj (f : Y ⟶ X) [Flat f] (y : Y) : Function.Injective (Ideal.map (f.mapOs y)) := by
  let := (f.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (f y)) (Y.Os y) := f.faithfullyFlat_mapOs y
  exact Ideal.map_injective_of_faithfullyFlat

def pull (f : Y ⟶ X) (J : IdealFamily X) : IdealFamily Y :=
  fun y ↦ (J (f y)).map (f.mapOs y)

theorem pull_comp (g : Z ⟶ Y) (f : Y ⟶ X) (J : IdealFamily X) :
    pull g (pull f J) = pull (g ≫ f) J := by
  funext z
  simp only [pull,Ideal.map_map,Scheme.Hom.comp_mapOs]
  rfl

theorem pull_congr (g : Z ⟶ Y) (z : Z) {J K : IdealFamily Y} (e : J (g z) = K (g z)) :
    pull g J z = pull g K z := congrArg (Ideal.map (g.mapOs z)) e

theorem pull_cancel (g : Z ⟶ Y) [Flat g] (z : Z) {J K : IdealFamily Y}
    (e : pull g J z = pull g K z) : J (g z) = K (g z) := map_inj g z e

variable (D : Atlas S) (I : IdealFamily D.U) (L : D.R → IdealFamily D.U)
  (eq : ∀ r, pull D.t (L r) r = pull D.s I r)

def translates : Families D.U := fun x ↦ (fun r ↦ L r x) '' (D.t ⁻¹' {x})

theorem translates_finite [QuasiCompact D.t] (x : D.U) : (translates D L x).Finite := by
  have := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified D.t
  exact (D.t.finite_preimage_singleton x).image _

include eq

theorem distinguished (x : D.U) : I x ∈ translates D L x := by
  have h := pull_congr D.unit x (eq (D.unit x))
  rw [pull_comp,pull_comp,D.unit_s,D.unit_t] at h
  refine ⟨D.unit x, show D.t (D.unit x) = x by rw [← Scheme.Hom.comp_apply,D.unit_t]; rfl, ?_⟩
  exact pull_cancel (𝟙 D.U) x h

theorem pair (q r : D.R) (e : D.t q = D.s r) :
    ∃ u : D.R, D.t u = D.t r ∧ pull D.s (L q) r = pull D.t (L u) r := by
  obtain ⟨z,hl,hr⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.t) (g := D.s) q r e
  let u := D.mul z
  refine ⟨u, by dsimp [u]; rw [← Scheme.Hom.comp_apply,D.mul_t,Scheme.Hom.comp_apply,hr], ?_⟩
  have h₁ : pull D.t (L q) ((pullback.fst D.t D.s) z) = pull D.s I ((pullback.fst D.t D.s) z) :=
    by rw [hl]; exact eq q
  have h := pull_congr (pullback.fst D.t D.s) z h₁
  have k := pull_congr D.mul z (eq u)
  rw [pull_comp,pull_comp,D.mul_s,D.mul_t] at k
  rw [pull_comp,pull_comp,pullback.condition] at h
  rw [← hr]
  apply pull_cancel (pullback.snd D.t D.s) z
  rw [pull_comp,pull_comp]
  exact h.trans k.symm

theorem forward (r : D.R) : pullSet D.s (translates D L) r ⊆ pullSet D.t (translates D L) r := by
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  obtain ⟨u,hu,he⟩ := pair D I L eq q r hq
  exact ⟨L u (D.t r),⟨u,hu,rfl⟩,he.symm⟩

omit eq in
theorem pullSet_comp (g : Z ⟶ Y) (f : Y ⟶ X) (F : Families X) :
    pullSet g (pullSet f F) = pullSet (g ≫ f) F := by
  funext z
  simp only [pullSet,Scheme.Hom.comp_mapOs,Set.image_image,Ideal.map_map]
  rfl

theorem invariant : pullSet D.s (translates D L) = pullSet D.t (translates D L) := by
  funext r
  refine Set.Subset.antisymm (forward D I L eq r) ?_
  have h : pullSet D.inv (pullSet D.s (translates D L)) r ⊆
      pullSet D.inv (pullSet D.t (translates D L)) r := Set.image_mono (forward D I L eq (D.inv r))
  rw [pullSet_comp,pullSet_comp,D.inv_s,D.inv_t] at h
  exact h

#print axioms distinguished
#print axioms pair
#print axioms invariant
end
end Positive.Whole.IsolatedCentre

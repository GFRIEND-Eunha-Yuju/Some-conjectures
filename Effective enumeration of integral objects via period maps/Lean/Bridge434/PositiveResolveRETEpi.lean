import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Affine.Low
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Analysis.Complex.Polynomial.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme
namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

theorem retEpi {T Y : SFT (Sp ℂ)} (p : T ⟶ Y) [Smooth Y.π] [Etale p.hom]
    [IsFinite p.hom] [Surjective p.hom] (s : (Sp ℂ).pt ℂ) (x : Γ(T.X, ⊤))
    (h : ∀ a b : T.pt s, p.pt a = p.pt b → a.val.hom.appTop x = b.val.hom.appTop x) :
    (pullback.fst p.hom p.hom).appTop x = (pullback.snd p.hom p.hom).appTop x := by
  let f := pullback.fst p.hom p.hom
  let g := pullback.snd p.hom p.hom
  have ht : Smooth T.π := by rw [← p.over]; infer_instance
  have : AlgebraicGeometry.IsReduced T.X := Smooth.isReduced T.π
  have : AlgebraicGeometry.IsReduced (pullback p.hom p.hom) := Smooth.isReduced f
  have eq : f ≫ p.hom = g ≫ p.hom := pullback.condition
  have over : g ≫ T.π = f ≫ T.π := by
    rw [← p.over, ← Category.assoc, ← eq, Category.assoc]
  let d := f.appTop x - g.appTop x
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot
  apply le_bot_iff.mp
  intro y hy
  let U := (pullback p.hom p.hom).basicOpen d
  obtain ⟨z,hz⟩ := (f ≫ T.π).exists_geom_of_locallyClosed s
    (show (U : Set ↥(pullback p.hom p.hom)).Nonempty from ⟨y,hy⟩) U.isOpen.isLocallyClosed
  let a : T.pt s := ⟨f.pt z.val, by rw [← Scheme.pt.pt_comp]; exact z.property⟩
  let b : T.pt s := ⟨g.pt z.val, by rw [← Scheme.pt.pt_comp, over]; exact z.property⟩
  have ab : p.pt a = p.pt b := by
    apply Subtype.ext
    change p.hom.pt (f.pt z.val) = p.hom.pt (g.pt z.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, eq]
  have zero : z.val.hom.appTop d = 0 := by
    rw [show d = f.appTop x - g.appTop x from rfl, map_sub, sub_eq_zero]
    exact h a b ab
  have hm : IsLocalRing.closedPoint ℂ ∈ z.val.hom ⁻¹ᵁ
      (pullback p.hom p.hom).basicOpen d := hz
  rw [Scheme.Hom.preimage_basicOpen_top, zero, Scheme.basicOpen_zero] at hm
  exact False.elim hm

end Positive


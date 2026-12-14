import Q474.Geometry.QueryCertificate
import Q474.Geometry.QueryOpen
import Q474.Geometry.ProjectionSearch
import Q474.Arithmetic.NonzeroDescent

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

variable {α K : Type} [Fintype α] [Field K] [NumberField K]

def queryTest (C : QueryCertificate) (a : K) (rel : List Rational.Code)
    (s : List (MvPolynomial (Bool × Option α) K)) : ProjectionTest K :=
  fun X Y p t f hf J i => ∃ z, C K a rel X Y p t f hf J i z ∧ queryHit s a z

set_option maxHeartbeats 1300000 in
theorem queryTest.complete (C : QueryCertificate) (sound : QuerySound C)
    (complete : QueryComplete C) (a : K) (rel : List Rational.Code)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (ha : _root_.IsIntegral ℤ a)
    (hr : Rational.Relation a rel) (g : α → K) (s : List (MvPolynomial (Bool × Option α) K))
    (X Y : SchFT K) (p : Y ⟶ X) (t : Shape) (f : X ⟶ target t (base (Sp K)))
    (hf : IsClosedImmersion f.hom) (J : Y.X.IdealSheafData) (i : Fin t.n)
    (hd : displayData g s X Y p (embeddingOpen (shapeEmbedding f hf)) (shapeEmbedding f hf) J i) :
    queryTest C a rel s X Y p t f hf J i := by
  have hX : AlgebraicGeometry.IsIntegral X.X := hd.1
  have hY : AlgebraicGeometry.IsIntegral Y.X := hd.2.1
  have hs : Smooth Y.π := hd.2.2.1
  have hp : IsProjective Y.π := hd.2.2.2.1
  have he : (J.support : Set Y.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set X.X)ᶜ := hd.2.2.2.2.2.1
  obtain ⟨z,hz⟩ := complete K a rel hgen ha hr X Y p t f hf J i he hd.2.2.2.2.1
    hd.2.2.2.2.2.2.1
  unfold queryTest
  exact ⟨z,hz,queryHit.of_display g s a p (shapeEmbedding f hf) J i hd z
    (sound K a rel hgen ha hr X Y p t f hf J i he z hz)⟩

set_option maxHeartbeats 1900000 in
theorem semi_queryHit (C : QueryCertificate) (sound : QuerySound C) (test : QuerySemi C) :
    Can (ALL (ι k : Type) [Fintype ι] [Field k] [NumberField k] [ERep ι] [ERep k],
      finData ι ⟶ₑ enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code) (s : List (MvPolynomial (Bool × Option ι) k)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
      ESCH k U V, INPUT (p : V ⟶ U) (t : Shape)
      (f : U ⟶ target t (base (Sp k))) (J : V.X.IdealSheafData) (i : Fin t.n),
      ALL (_ : AlgebraicGeometry.IsIntegral U.X) (_ : AlgebraicGeometry.IsIntegral V.X)
        (_ : Smooth V.π) (_ : IsProjective V.π) (hf : IsClosedImmersion f.hom)
        (_ : (J.support : Set V.X) = p.hom ⁻¹' (embeddingOpen (shapeEmbedding f hf) : Set U.X)ᶜ),
      INPUT z : ProjectionQuery k t.n, semi (C k a rel U V p t f hf J i z ∧ queryHit s a z)) := by
  unfold QuerySemi at test
  eff_intro' ι k a rel s hgen ha hr U V p t f J i hu hv hs hproj hf he z
  eff_apply can_semi_and
  · eff_apply test k a rel hgen ha hr U V p t f J i hu hv hs hproj hf he z <;> eff
  eff_intro hz
  have hvz := sound k a rel hgen ha hr U V p t f hf J i he z hz
  unfold queryHit
  eff_apply semi_solverWitness ι k s a z.1.2 z.2.1 z.2.2.1 t.n z.2.2.2.1
    (queryValid.encoded a p (shapeEmbedding f hf) J i z hvz) <;> eff

end
end Q474.Geometry


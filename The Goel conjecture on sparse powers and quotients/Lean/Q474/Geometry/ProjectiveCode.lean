import Q474.Geometry.EquationSearch
import Q474.Decision.PrimitivePolys
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K : Type} [Field K] {X : SchFT K} {s : Shape}
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)

theorem shape_inclusion :
    (shapeEmbedding f hf).inclusion = f.hom := by
  have h : f.hom ≫ prod.fst = X.π := by simpa [target, base] using f.over
  change prod.lift X.π (f.hom ≫ prod.snd) = f.hom
  erw [← h, ← prod.comp_lift,prod.lift_fst_snd,Category.comp_id]

theorem shape_defines {B : List (MvPolynomial (Fin s.n) K)}
    (h : realizesIdeal s f.hom.ker B) : (shapeEmbedding f hf).Defines B := by
  obtain ⟨hh,he⟩ := h
  refine ⟨hh,?_⟩
  change ((ambientIdeal s B hh).support : Set (target s (base (Sp K))).X) = _
  erw [he, Scheme.Hom.support_ker, hf.isClosedEmbedding.isClosed_range.closure_eq,
    shape_inclusion]

set_option maxHeartbeats 1200000 in
theorem effective_projective_equations :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤) (_ : Rational.Relation a rel),
      ESCH k U, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k))),
      ALL (hg : IsClosedImmersion g.hom),
      FIND q : EqProjective, q.Encodes a (shapeEmbedding g hg)) := by
  eff_intro' k a rel hgen hr U t g hg
  letI : IsClosedImmersion g.hom := hg
  eff_obtain B hB := equations_search k t g.hom.ker
  · eff
  · eff
  · eff
  eff_obtain ps hps := effective_write_polys k a rel hgen hr t.n B
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use (t.n,ps)
  · eff
  refine ⟨rfl,?_⟩
  change (shapeEmbedding g hg).Defines (ps.map fun q => Poly.val q a t.n)
  erw [hps.values]
  exact shape_defines g hg hB

end
end Q474.Geometry

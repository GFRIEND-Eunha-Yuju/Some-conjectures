import Q474.Geometry.ContactEquations
import Q474.Counter.ClosedGraph
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 1500

theorem contact_cuts_out {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {e : ProjectiveEmbedding π} {D : Set X} {B : List (MvPolynomial (Fin e.n) K)}
    (h : e.Cuts D B) : e.CutsOut D B := by
  refine ⟨h.1,?_⟩
  intro F _ x v hv
  apply h.2 x v
  have he : @PSpace.coordinateRatio e.ι = fun i j => ⟨PSpace.chart i, PSpace.ratio i j⟩ :=
    funext fun i => funext fun j =>
      (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm
  unfold ProjectiveEmbedding.HasCoordinates PSpace.HasCoordinates at hv
  rw [he] at hv
  refine ⟨hv.1,?_⟩
  intro T _ _ f i hi j
  rw [PSpace.normVec, dite_eq_left hi]
  exact hv.2 f i j hi

def chartContact (n : ℕ) (ps : List Poly) : ContactCode :=
  ContactCode.homogeneous [] (ProjectiveEmbedding.chartRecipe n) ps

theorem chartContact_valid {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} (e : ProjectiveEmbedding π) (a : K) (D : Set X) (ps : List Poly)
    (h : e.Cuts D (ps.map fun q => q.val a e.n)) (i : Fin e.n) :
    (Solvers.Homogeneous.mk ∅ e _ (contact_cuts_out h)).HasCode a (e.patch i)
      (chartContact e.n ps) := by
  refine ⟨by simp [ContactCode.Excludes],rfl,_,ps,rfl,?_,rfl⟩
  intro F _ x hx
  obtain ⟨hn,hu⟩ := e.presented_patch a i x hx
  refine ⟨hn,?_⟩
  intro ys hy
  obtain ⟨v,hv,he⟩ := hu ys hy
  exact ⟨v,Counter.coordinates_of_rep _ _ hv,he⟩

set_option maxHeartbeats 2200000 in
theorem effective_chart_contacts :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤) (_ : Rational.Relation a rel),
      ESCH k U, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k))) (J : U.X.IdealSheafData),
      ALL (hg : IsClosedImmersion g.hom),
      FIND v : EqProjective × List Poly,
        v.1.Encodes a (shapeEmbedding g hg) ∧
        ∃ c : Solvers.Homogeneous U.π J.support, c.embedding = shapeEmbedding g hg ∧
          c.S = ∅ ∧ ∀ i : Fin t.n, (v.1.chart i).Encodes a ((shapeEmbedding g hg).patch i) ∧
            c.HasCode a ((shapeEmbedding g hg).patch i) (chartContact t.n v.2)) := by
  eff_intro' k a rel hgen hr U t g J hg
  eff_obtain q hq := effective_projective_equations k a rel hgen hr U t g hg
  all_goals try eff
  eff_obtain ps hp := effective_shape_cuts k a rel hgen hr U t g J hg
  all_goals try eff
  eff_use (q,ps)
  · eff
  exact ⟨hq,⟨∅,shapeEmbedding g hg,_,contact_cuts_out hp⟩,rfl,rfl,
    fun i => ⟨hq.chart i,chartContact_valid _ _ _ _ hp i⟩⟩

end
end Q474.Geometry

import Q472.Abelian.Points
import Q472.Abelian.SchemeRigidity

/-!
Two scheme morphisms acting on rational points. The geometric equivalence
and the two maps on schemes enter only the proof. Arithmetic evaluation
and equality are on the encoded type X.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472.Abelian

universe u

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom]

local instance commPoints : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable {X : Type*} [AddCommGroup X]
  (e : X ≃+ Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G))

theorem affine_of_scheme (F : G ⟶ G) (f : X → X)
    (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F)) :
    Presentation.AffineIdentity f := by
  apply affine_of_evaluation e f (Geometry.Rigidity.linearPart F)
    (Additive.ofMul ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ G) ≫ F))
  intro x
  rw [Geometry.Rigidity.linearPart_add_offset, ef]

variable [DecidableEq X]

theorem compileScheme_hit (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
    (F H : G ⟶ G) (f g : X → X)
    (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F))
    (eg : ∀ x, e (g x) = Additive.ofMul ((e x).toMul ≫ H))
    (tests : Presentation.FibreTests X) (p q : X) :
    letI : IsNoetherian ℤ X := coordinates_noetherian e fg
    (∃ n m : ℕ,
      (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul) ↔
    ∃ c ∈ pointJobs f g (affine_of_scheme e F f ef) (affine_of_scheme e H g eg)
      tests p q, ∃ k l : ℕ, c.problem.Hit k l := by
  letI : IsNoetherian ℤ X := coordinates_noetherian e fg
  exact pointJobs_hit e f g (affine_of_scheme e F f ef) (affine_of_scheme e H g eg)
    tests p q (fun x => Additive.ofMul (x.toMul ≫ F))
    (fun x => Additive.ofMul (x.toMul ≫ H)) ef eg

end Q472.Abelian

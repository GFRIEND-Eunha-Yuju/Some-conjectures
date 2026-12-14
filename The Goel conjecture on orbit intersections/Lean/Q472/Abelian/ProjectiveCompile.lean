import Q472.Abelian.SchemeCompile
import Q472.Abelian.Coordinates
import Q472.Abelian.Codes
import Q472.Abelian.FieldRoots

/-!
The projective reduction uses the rational and geometric meaning of the
input formulas. Finite generation and finiteness of geometric torsion are
the two results supplied by the separate Mordell development.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonObj
namespace Q472.Abelian

variable {R S K X : Type*} [CommRing R] [CommRing S] [Field K] [NumberField K]
  [Algebra K S] [AddCommGroup X] [Encodable S] [DecidableEq S] [DecidableEq K]
  [DecidableEq X] {d s : ℕ}

def projectiveTests {B : Type*} [AddCommGroup B] (P : Coordinates R S K X d s)
    (realizes : P.Realizes B)
    (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : B, {z : B | m • z = y}.Finite)
    (basis : FieldRoots.Data K) : Presentation.FibreTests X :=
  letI := basis.operations
  P.tests realizes finite (Codes.ofOperations K S) (FieldRoots.roots basis)
    (FieldRoots.roots_spec basis)

variable {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom]

local instance commModels : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

abbrev GeometricPoints (G : Over (Spec (.of K))) :=
  Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ G)

theorem compileProjective_hit
    (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
    (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
      {z : GeometricPoints G | m • z = y}.Finite)
    (basis : FieldRoots.Data K) (P : Coordinates R S K X d s)
    (realizes : P.Realizes (GeometricPoints G))
    (e : X ≃+ Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
    (F H : G ⟶ G) (f g : X → X)
    (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F))
    (eg : ∀ x, e (g x) = Additive.ofMul ((e x).toMul ≫ H))
    (p q : X) :
    letI : IsNoetherian ℤ X := coordinates_noetherian e fg
    (∃ n m : ℕ,
      (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul) ↔
    ∃ c ∈ pointJobs f g (affine_of_scheme e F f ef) (affine_of_scheme e H g eg)
      (projectiveTests P realizes finite basis) p q, ∃ k l : ℕ, c.problem.Hit k l :=
  compileScheme_hit e fg F H f g ef eg (projectiveTests P realizes finite basis) p q

end Q472.Abelian

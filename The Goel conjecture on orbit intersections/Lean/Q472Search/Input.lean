import Q472Search.ProjectiveDecision
import Q472.Abelian.InputBasis

open CategoryTheory AlgebraicGeometry
open scoped MonObj
namespace Q472.Input
open Q472.Abelian

set_option maxHeartbeats 1400000

variable {R S K X : Type*} [CommRing R] [CommRing S] [Field K] [NumberField K]
  [Algebra K S] [AddCommGroup X] [Encodable S] [DecidableEq S] [DecidableEq K]
  [DecidableEq X] {d s : ℕ}

variable {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

local instance commOriginal : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
    {z : GeometricPoints G | m • z = y}.Finite)
  (field : Arithmetic.Frame K) (P : Coordinates R S K X d s)
  (realizes : P.Realizes (GeometricPoints G))
  (e : X ≃+ Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (F H : G ⟶ G) (f g : X → X)
  (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F))
  (eg : ∀ x, e (g x) = Additive.ofMul ((e x).toMul ≫ H))
  (p q : X)



def decideOrbits : Bool :=
  ProjectiveDecision.intersect fg finite (InputBasis.data field) P realizes e F H f g ef eg p q

def witness : Option (ℕ × ℕ) :=
  ProjectiveDecision.search fg finite (InputBasis.data field) P realizes e F H f g ef eg p q

theorem decideOrbits_iff :
    decideOrbits fg finite field P realizes e F H f g ef eg p q = true ↔
      ∃ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul :=
  ProjectiveDecision.intersect_iff fg finite (InputBasis.data field) P realizes e F H f g ef eg p q

theorem witness_spec :
    match witness fg finite field P realizes e F H f g ef eg p q with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul ≠ (fun x => x ≫ H)^[m] (e q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul :=
  ProjectiveDecision.search_spec fg finite (InputBasis.data field) P realizes e F H f g ef eg p q

end Q472.Input

#print axioms Q472.Input.decideOrbits_iff
#print axioms Q472.Input.witness_spec

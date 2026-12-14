import Q472Search.Total
import Q472.Presentation.Witness

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace Q472.ProjectiveDecision

open Q472.Abelian Q472.Presentation
set_option maxHeartbeats 1400000

variable {R S K X : Type*} [CommRing R] [CommRing S] [Field K] [NumberField K]
  [Algebra K S] [AddCommGroup X] [Encodable S] [DecidableEq S] [DecidableEq K]
  [DecidableEq X] {d s : ℕ}

variable {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

local instance commWitness : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

variable (fg : Group.FG (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (finite : ∀ m : ℕ, 2 ≤ m → ∀ y : GeometricPoints G,
    {z : GeometricPoints G | m • z = y}.Finite)
  (basis : FieldRoots.Data K) (P : Coordinates R S K X d s)
  (realizes : P.Realizes (GeometricPoints G))
  (e : X ≃+ Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
  (F H : G ⟶ G) (f g : X → X)
  (ef : ∀ x, e (f x) = Additive.ofMul ((e x).toMul ≫ F))
  (eg : ∀ x, e (g x) = Additive.ofMul ((e x).toMul ≫ H))
  (p q : X)


def intersect : Bool :=
  Witness.decision @Dispatch.solve fg finite basis P realizes e F H f g ef eg p q

def search : Option (ℕ × ℕ) :=
  Witness.recover @Dispatch.solve @Dispatch.solve_iff fg finite basis P realizes e F H f g ef eg p q

theorem intersect_iff :
    intersect fg finite basis P realizes e F H f g ef eg p q = true ↔
      ∃ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul :=
  Witness.decision_iff @Dispatch.solve @Dispatch.solve_iff fg finite basis P realizes e F H f g ef eg p q

theorem search_spec :
    match search fg finite basis P realizes e F H f g ef eg p q with
    | none => ∀ n m : ℕ, (fun x => x ≫ F)^[n] (e p).toMul ≠ (fun x => x ≫ H)^[m] (e q).toMul
    | some (n,m) => (fun x => x ≫ F)^[n] (e p).toMul = (fun x => x ≫ H)^[m] (e q).toMul := by
  unfold search
  cases hb : Witness.decision @Dispatch.solve fg finite basis P realizes e F H f g ef eg p q with
  | false =>
    obtain ⟨h, hn⟩ := Witness.negative @Dispatch.solve @Dispatch.solve_iff fg finite basis P
      realizes e F H f g ef eg p q hb
    rw [h]
    exact hn
  | true =>
    obtain ⟨n,m,h,he⟩ := Witness.positive @Dispatch.solve @Dispatch.solve_iff fg finite basis P
      realizes e F H f g ef eg p q hb
    rw [h]
    exact he

end Q472.ProjectiveDecision

#print axioms Q472.ProjectiveDecision.intersect_iff
#print axioms Q472.ProjectiveDecision.search_spec

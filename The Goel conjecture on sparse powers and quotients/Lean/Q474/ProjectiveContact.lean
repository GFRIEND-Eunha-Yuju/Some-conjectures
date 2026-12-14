import Q474.GroundPoint
import OAI.NumberTheory.EffectiveVojta.HomogeneousEquations
import OAI.NumberTheory.EffectiveVojta.PrimitiveNormalization

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith
namespace Q474

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (π : X ⟶ Sp K)

theorem homogeneous_on_embedding (e : ProjectiveEmbedding π) (D : Set X) (h : IsClosed D)
    (S : Finset (FinPlace K)) :
    ∃ c : Solvers.Homogeneous π D, c.embedding = e ∧ c.S = S := by
  obtain ⟨B,hB,hc⟩ := e.exists_cuts h
  refine ⟨⟨S,e,B,hB,?_⟩,rfl,rfl⟩
  intro F _ x v hv
  apply hc x v
  have he : @PSpace.coordinateRatio e.ι = fun i j => ⟨PSpace.chart i, PSpace.ratio i j⟩ :=
    funext fun i => funext fun j =>
      (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm
  unfold ProjectiveEmbedding.HasCoordinates PSpace.HasCoordinates at hv
  rw [he] at hv
  refine ⟨hv.1,?_⟩
  intro T _ _ f i hi j
  rw [PSpace.normVec, dite_eq_left hi]
  exact hv.2 f i j hi

theorem homogeneous_pair [IsProjective π] (B D : Set X) (hb : IsClosed B) (hd : IsClosed D)
    (S : Finset (FinPlace K)) :
    ∃ (c : Solvers.Homogeneous π B) (d : Solvers.Homogeneous π D),
      c.embedding = d.embedding ∧ c.S = S ∧ d.S = S := by
  obtain ⟨ι,hi,j,hj⟩ := IsProjective.embedding (f := π)
  letI := Fintype.ofFinite ι
  let e : ProjectiveEmbedding π := ⟨ι,_,(Fintype.equivFin ι).symm,j,hj⟩
  obtain ⟨c,hc,hs⟩ := homogeneous_on_embedding π e B hb S
  obtain ⟨d,he,ht⟩ := homogeneous_on_embedding π e D hd S
  exact ⟨c,d,hc.trans he.symm,hs,ht⟩

end Q474

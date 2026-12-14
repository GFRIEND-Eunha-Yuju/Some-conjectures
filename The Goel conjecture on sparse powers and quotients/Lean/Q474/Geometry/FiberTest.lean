import Q474.Geometry.StandardCode
import Q474.Counter.GraphEmbedding
import Q474.Decision.FiberChart

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof
noncomputable section

theorem closed_point_tests {R : Type} [CommRing R] [IsNoetherianRing R]
    {Y Z : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i] (x : Z.pt R) :
    ∃ L : List R, ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (σ : R →+* A),
      (∀ r ∈ L, σ r = 0) ↔ x.map σ ∈ Set.range i.pt := by
  let g := pullback.snd i x.hom
  obtain ⟨L,h⟩ := (ImmTest.iff_list false g).mp (inferInstance : IsClosedImmersion g)
  refine ⟨L,?_⟩
  intro A _ _ σ
  specialize h (Sp.pt σ)
  rw [Sp.toRingHom_pt] at h
  refine h.symm.trans ?_
  rw [← Scheme.pt.pt_hom]
  have H := IsPullback.of_hasPullback i x.hom
  constructor
  · rintro ⟨z,hz⟩
    rw [← hz]
    exact ⟨_,H.pt_comm z⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,H.ptLift_snd y (Sp.pt σ) hy⟩

variable {K : Type} [Field K] {X Y : SchFT K}
    (T : AP K) (t : T.obj ⟶ X) (p : Y ⟶ X) {s : Shape}
    (f : Y ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)

def fiberInclusion : pullback p.hom t.hom ⟶ T.obj.X ⨯ PSpace s.I :=
  prod.lift (pullback.snd p.hom t.hom) (pullback.fst p.hom t.hom ≫ f.hom ≫ prod.snd)

include hf in
theorem fiberInclusion_closed : IsClosedImmersion (fiberInclusion T t p f) := by
  have hc : IsClosedImmersion (prod.lift (p.hom ≫ X.π) (f.hom ≫ prod.snd)) := by
    rw [p.over]
    exact (shapeEmbedding f hf).closed
  exact Counter.closed_graph_embedding X.π p.hom t.hom (f.hom ≫ prod.snd)

end
end Q474.Geometry

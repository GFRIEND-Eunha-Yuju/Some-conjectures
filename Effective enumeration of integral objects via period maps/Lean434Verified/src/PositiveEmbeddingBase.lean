import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.EffectiveVojta
namespace Positive
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {F M : Type} [Field F] [Field M] {σ : F →+* M}
  {Y Y' : Scheme.{0}} {π : Y ⟶ Sp F} {π' : Y' ⟶ Sp M} {b : Y' ⟶ Y}
  (sq : IsPullback b π' π (Sp.map σ)) (e : ProjectiveEmbedding π)

def embeddingBase : ProjectiveEmbedding π' where
  ι := e.ι
  n := e.n
  index := e.index
  j := b ≫ e.j
  closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prodLift_of_isPullback sq e.j) e.closed

theorem embeddingBase_patch (i : Fin e.n) :
    ((embeddingBase sq e).patch i).U = b ⁻¹ᵁ (e.patch i).U := by
  change (b ≫ e.j) ⁻¹ᵁ PSpace.chart (e.index i) = b ⁻¹ᵁ (e.j ⁻¹ᵁ PSpace.chart (e.index i))
  rw [Scheme.Hom.comp_preimage]

theorem embeddingBase_raw (i j : Fin e.n) :
    ((embeddingBase sq e).patch i).z j = b.rawMap ((e.patch i).z j) := by
  change (b ≫ e.j).rawMap ((PSpace e.ι).rawOf _
    (PSpace.ratio (e.index i) (e.index j))) = b.rawMap (e.ratio i j)
  rw [Scheme.Hom.comp_rawMap] <;> rfl

theorem embeddingBase_ev (i : Fin e.n) {R : Type} [CommRing R] [IsLocalRing R]
    (z : Y'.pt R) (j : Fin e.n) :
    ((embeddingBase sq e).patch i).ev z j = (e.patch i).ev (b.pt z) j := by
  change z.eval (((embeddingBase sq e).patch i).z j) = (b.pt z).eval ((e.patch i).z j)
  rw [embeddingBase_raw, Scheme.pt.eval_pt]

end
end Positive

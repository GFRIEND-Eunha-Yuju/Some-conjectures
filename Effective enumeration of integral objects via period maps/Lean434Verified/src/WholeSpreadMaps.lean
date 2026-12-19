import PositiveSpreadFinite

/-! # Simultaneous spreading of the three maps on prescribed uniform models -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Spread

namespace Positive.Whole

/-- On a common tail of the given models, spread the finite étale cover, the open
immersion and the map to the target. The three maps recover the specified arrows
at the apex; the map to the target need not be dominant or surjective. -/
theorem spread_maps {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {X V N Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    (UX : Unif S X) (UV : Unif S V) (UN : Unif S N) (UY : Unif S Y)
    (q : V ⊤ ⟶ N ⊤) (j : X ⊤ ⟶ V ⊤) (g : X ⊤ ⟶ Y ⊤)
    [hf : IsFinite q.hom] [he : Etale q.hom] [hs : Surjective q.hom]
    [ho : IsOpenImmersion j.hom] :
    From c fun d h =>
      ∃ (q' : ∀ i : Scope d, V (i.up h) ⟶ N (i.up h))
        (j' : ∀ i : Scope d, X (i.up h) ⟶ V (i.up h))
        (g' : ∀ i : Scope d, X (i.up h) ⟶ Y (i.up h)),
        (UV.res h).Hom (UN.res h) q' ∧ (UX.res h).Hom (UV.res h) j' ∧
        (UX.res h).Hom (UY.res h) g' ∧ q' ⊤ = q ∧ j' ⊤ = j ∧ g' ⊤ = g ∧
        ∀ i : Scope d, IsFinite (q' i).hom ∧ Etale (q' i).hom ∧
          Surjective (q' i).hom ∧ IsOpenImmersion (j' i).hom := by
  refine ((UV.spread_hom UN q).and ((UX.spread_hom UV j).and (UX.spread_hom UY g))).bind ?_
  rintro b hcb ⟨⟨Q, hQ⟩, ⟨J, hJ⟩, ⟨G, hG⟩⟩
  have props := (hQ.spread @IsFinite hf).and ((hQ.spread @Etale he).and
    ((hQ.spread @Surjective hs).and (hJ.spread @IsOpenImmersion ho)))
  refine props.from_scope.mono ?_
  intro d hbd hd
  exact ⟨_, _, _, hQ.res hbd, hJ.res hbd, hG.res hbd, rfl, rfl, rfl, hd⟩

#print axioms spread_maps
end Positive.Whole

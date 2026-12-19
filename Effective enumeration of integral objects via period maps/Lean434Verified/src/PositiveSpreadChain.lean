import OAI.NumberTheory.Transcendence.Geo.Spread.Unif

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem spread_chain {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {X V N Z Y : ∀ i : Scope c, SFT (S.obj i.idx)}
    (UX : Unif S X) (UV : Unif S V) (UN : Unif S N) (UZ : Unif S Z) (UY : Unif S Y)
    (j : X ⊤ ⟶ V ⊤) (q : V ⊤ ⟶ N ⊤) (p : N ⊤ ⟶ Z ⊤) (g : X ⊤ ⟶ Y ⊤) :
    From c fun d h =>
      Lifts (fun i : Scope d => X (i.up h) ⟶ V (i.up h)) j ((UX.res h).Hom (UV.res h)) ∧
      Lifts (fun i : Scope d => V (i.up h) ⟶ N (i.up h)) q ((UV.res h).Hom (UN.res h)) ∧
      Lifts (fun i : Scope d => N (i.up h) ⟶ Z (i.up h)) p ((UN.res h).Hom (UZ.res h)) ∧
      Lifts (fun i : Scope d => X (i.up h) ⟶ Y (i.up h)) g ((UX.res h).Hom (UY.res h)) :=
  (UX.spread_hom UV j).and ((UV.spread_hom UN q).and
    ((UN.spread_hom UZ p).and (UX.spread_hom UY g)))

#print axioms spread_chain
end Positive

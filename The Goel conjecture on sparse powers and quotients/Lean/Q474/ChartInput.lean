import Q474.Geometry.ChartContact
import Q474.OrderedRecipe

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
namespace Q474
noncomputable section

def chartInput (rel : Coeff) (q : EqPatch) (h g : HeightCode) (c : ContactCode)
    (r : RatCode) : Input := ((rel,[(q,h,g,c)]),1,r)

theorem chartInput_encoded {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ sp K) [Smooth π] [IsProjective π]
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (c : Solvers.Homogeneous π D.support)
    (p : Patch π) (hp : (p.U : Set X).Nonempty)
    (ε : ℚ) (he : 0 < ε) (a : K) (rel : Coeff) (q : EqPatch)
    (h g : HeightCode) (v : ContactCode) (r : RatCode)
    (ha : rel.Represents a) (hr : r.val = ε) (hq : q.Encodes a p)
    (hh : H.Realizes (𝟙 X) p a h) (hg : G.Realizes (𝟙 X) p a g)
    (hc : c.HasCode a p v) :
    (projectiveInput π D nc A line big H G (Sum.inr c) p hp ε he).Encoded a
      (chartInput rel q h g v r) :=
  ⟨ha,rfl,hr,.cons ⟨hq,hh,hg,hc⟩ .nil⟩

end
end Q474

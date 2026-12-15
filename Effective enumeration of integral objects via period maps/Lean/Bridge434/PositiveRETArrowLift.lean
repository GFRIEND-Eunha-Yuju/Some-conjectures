import PositiveRETAnalyticAction
import PositiveRETArrowBase
import PositiveActionPullback
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_arrow_lift {S : Scheme.{0}} {D : Atlas S} [IsSeparated D.t] [QuasiCompact D.t]
    {X N : SchFT ℂ} [Smooth X.π] (q : X ⟶ N) (a : N.X ⟶ D.U)
    (ha : HasAction D a N.π) :
    ∃ (P : SchFT ℂ) (e : pullback D.t (q.hom ≫ a) ≅ P.X) (l : P ⟶ X) (r : P ⟶ N),
      AlgebraicGeometry.IsReduced P.X ∧ e.hom ≫ l.hom = pullback.snd D.t (q.hom ≫ a) ∧
      e.hom ≫ r.hom ≫ a = pullback.fst D.t (q.hom ≫ a) ≫ D.s := by
  obtain ⟨P,e,l,hl,hred⟩ := ret_arrow_base D (X := X) (q.hom ≫ a)
  obtain ⟨b,hπ,hb⟩ := ha
  let k := actionPullbackMap D.t a q.hom rfl
  have ho : (e.inv ≫ k ≫ b) ≫ N.π = P.π := by
    apply (cancel_epi e.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc,hπ]
    unfold k
    rw [actionPullbackMap_snd_assoc,q.over,← hl,Category.assoc,l.over]
  let r : P ⟶ N := ⟨e.inv ≫ k ≫ b,ho⟩
  refine ⟨P,e,l,r,hred,hl,?_⟩
  change e.hom ≫ (e.inv ≫ k ≫ b) ≫ a = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc,hb]
  exact actionPullbackMap_fst_assoc D.t a q.hom rfl D.s

#print axioms ret_arrow_lift
end Positive

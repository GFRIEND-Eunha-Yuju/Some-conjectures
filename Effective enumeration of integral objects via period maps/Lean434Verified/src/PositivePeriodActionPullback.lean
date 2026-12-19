import PositivePeriodAction
import PositivePeriodQuotientModel
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

open AlgebraicGeometry CategoryTheory Limits
namespace Positive
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

theorem period_action_pullback {R X V : SchFT ℂ} {I Q : Type} [Group Q] [TopologicalSpace Q]
    (s t : R ⟶ X) (q : V ⟶ X) (Z : FiberBundleCore I X.ratPt Q)
    (d : Z.TotalSpace ≃ₜ V.ratPt) (c : I → I → R.ratPt → Q)
    (action : ∀ (P : SchFT ℂ) (r : P ⟶ R) (l : P ⟶ V), l ≫ q = r ≫ s →
      ∃ b : P ⟶ V, b ≫ q = r ≫ t ∧ ∀ x : P.ratPt,
        b.pt x = d (retBundleArrow Z s.pt t.pt c (r.pt x) (d.symm (l.pt x)))) :
    ∃ b : pullback s q ⟶ V, b ≫ q = pullback.fst s q ≫ t ∧
      ∀ x : (pullback s q).ratPt, b.pt x =
        d (retBundleArrow Z s.pt t.pt c ((pullback.fst s q).pt x)
          (d.symm ((pullback.snd s q).pt x))) :=
  action (pullback s q) (pullback.fst s q) (pullback.snd s q) pullback.condition.symm

theorem period_action_laws {R X V P : SchFT ℂ} {I Q : Type} [Group Q] [TopologicalSpace Q]
    (s t : R ⟶ X) (q : V ⟶ X) (Z : FiberBundleCore I X.ratPt Q)
    (d : Z.TotalSpace ≃ₜ V.ratPt) (hd : ∀ z, q.pt (d z) = Z.proj z)
    (c : I → I → R.ratPt → Q) {W : I → Set X.ratPt} (hZ : Z.baseSet = W)
    (laws : PeriodQuotientLaws W s.pt t.pt c)
    (r : P ⟶ R) (l b : P ⟶ V) (hl : l ≫ q = r ≫ s)
    (hb : ∀ x : P.ratPt, b.pt x = d (retBundleArrow Z s.pt t.pt c (r.pt x) (d.symm (l.pt x)))) :
    (∀ x y : P.ratPt, s.pt (r.pt x) = s.pt (r.pt y) → t.pt (r.pt x) = t.pt (r.pt y) →
      l.pt x = l.pt y → b.pt x = b.pt y) ∧
    (∀ x : P.ratPt, s.pt (r.pt x) = t.pt (r.pt x) → b.pt x = l.pt x) ∧
    (∀ x y z : P.ratPt, t.pt (r.pt x) = s.pt (r.pt y) → s.pt (r.pt z) = s.pt (r.pt x) →
      t.pt (r.pt z) = t.pt (r.pt y) → l.pt y = b.pt x → l.pt z = l.pt x → b.pt y = b.pt z) := by
  obtain ⟨he,hi,hm⟩ := laws.model Z hZ d.toEquiv
    (r.pt : P.ratPt → R.ratPt) l.pt b.pt hb
  refine ⟨he,fun x hx => hi x hx ?_,hm⟩
  change s.pt (r.pt x) = Z.proj (d.symm (l.pt x))
  rw [← hd,d.apply_symm_apply,← SFT.pt_comp,← SFT.pt_comp,hl]

#print axioms period_action_pullback
#print axioms period_action_laws
end Positive


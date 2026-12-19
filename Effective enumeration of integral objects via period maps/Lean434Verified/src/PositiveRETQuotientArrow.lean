import PositiveRETBundleArrow
import PositiveRETQuotientModel
import PositiveRETArrowOpen
open AlgebraicGeometry CategoryTheory Limits Topology Bridge434.Cech
namespace Positive
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_quotient_arrow {R N P V : SchFT ℂ} (s t : R ⟶ N)
    {I Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Z : FiberBundleCore I N.ratPt Q) (tr : I → I → N.ratPt → Q)
    (htr : ∀ i j x v, Z.coordChange i j x v = tr i j x * v)
    (c : I → I → R.ratPt → Q)
    (hc : ∀ i j, ContinuousOn (c i j) (s.pt ⁻¹' Z.baseSet i ∩ t.pt ⁻¹' Z.baseSet j))
    (hchange : ∀ i j i' j' (r : R.ratPt), s.pt r ∈ Z.baseSet i → t.pt r ∈ Z.baseSet j →
      s.pt r ∈ Z.baseSet i' → t.pt r ∈ Z.baseSet j' →
      c i' j' r * tr i i' (s.pt r) = tr j j' (t.pt r) * c i j r)
    (q : V ⟶ N) [Etale q.hom] [IsSeparated q.hom] (e : Z.TotalSpace ≃ₜ V.ratPt)
    (he : ∀ z, q.pt (e z) = Z.proj z)
    (r : P ⟶ R) (l : P ⟶ V) (hl : l ≫ q = r ≫ s) :
    ∃ b : P ⟶ V, b ≫ q = r ≫ t ∧ ∀ x : P.ratPt,
      b.pt x = e (retBundleArrow Z s.pt t.pt c (r.pt x) (e.symm (l.pt x))) := by
  let z := fun x : P.ratPt => e.symm (l.pt x)
  have hz (x : P.ratPt) : Z.proj (z x) = s.pt (r.pt x) := by
    rw [← he]
    unfold z
    rw [e.apply_symm_apply, ← SFT.pt_comp,hl,SFT.pt_comp]
  have hcont := ret_bundle_arrow_continuous_map Z tr htr s.pt t.pt c
    (s.hom.continuous_an s.over) (t.hom.continuous_an t.over) hc hchange
    (r.pt : P.ratPt → R.ratPt) z (r.hom.continuous_an r.over)
    (e.symm.continuous.comp (l.hom.continuous_an l.over)) hz
  apply ret_full (r ≫ t) q _ (e.continuous.comp hcont)
  intro x
  simp only [Function.comp_apply,he,SFT.pt_comp]
  rfl

#print axioms ret_quotient_arrow
end Positive

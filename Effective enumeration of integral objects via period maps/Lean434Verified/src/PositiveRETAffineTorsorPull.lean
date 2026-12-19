import PositiveRETAffineTorsor
import OAI.NumberTheory.Transcendence.Geo.RET.Propagation

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem ret_affine_torsor_pull (A X : SchFT ℂ) [IsQuasiProjective A.π] [IsAffine A.X]
    [IrreducibleSpace A.X]
    (hn : ∀ x : A.X, IsDomain (A.X.Os x) ∧ IsIntegrallyClosed (A.X.Os x))
    (j : A ⟶ X) [IsOpenImmersion j.hom] [IsClosedImmersion j.hom]
    {E G : Type} [TopologicalSpace E] [T2Space E] [Group G] [Finite G]
    (f : E → X.ratPt) (h : FinCovering f) (hf : Function.Surjective f)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g k x, a (g * k) x = a g (a k x))
    (hover : ∀ g x, f (a g x) = f x) (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ (B : SchFT ℂ) (q : B ⟶ X)
      (e : {w : A.ratPt × E // j.pt w.1 = f w.2} ≃ₜ B.ratPt),
      IsFinite q.hom ∧ Etale q.hom ∧ ∀ z, q.pt (e z) = f z.val.2 := by
  let P := {w : A.ratPt × E // j.pt w.1 = f w.2}
  let l : P → A.ratPt := fun z => z.val.1
  have hl : FinCovering l := h.pullback (j.continuous_pt _)
  have hs : Function.Surjective l := by
    intro x
    obtain ⟨y,hy⟩ := hf (j.pt x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  let b : G → P → P := fun g z =>
    ⟨(z.val.1,a g z.val.2),z.property.trans (hover g z.val.2).symm⟩
  have hb (g : G) : Continuous (b g) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hc g).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have ho (z : P) : b 1 z = z := Subtype.ext (Prod.ext rfl (h1 _))
  have hp (g k : G) (z : P) : b (g * k) z = b g (b k z) :=
    Subtype.ext (Prod.ext rfl (hm g k _))
  have hfr (z : P) (g : G) (he : b g z = z) : g = 1 :=
    hfree z.val.2 g (congrArg (fun w : P => w.val.2) he)
  have ht (x y : P) (he : l x = l y) : ∃ g, b g x = y := by
    obtain ⟨g,hg⟩ := htrans x.val.2 y.val.2
      (x.property.symm.trans ((congrArg (fun w : A.ratPt => j.pt w) he).trans y.property))
    exact ⟨g,Subtype.ext (Prod.ext he hg)⟩
  obtain ⟨B,q,e,hq,het,he⟩ := ret_affine_torsor A hn l hl hs b hb ho hp
    (fun _ _ => rfl) hfr ht
  refine ⟨B,q ≫ j,e,?_,?_,fun z => ?_⟩
  · rw [SFT.comp_hom]
    infer_instance
  · rw [SFT.comp_hom]
    infer_instance
  · rw [SFT.pt_comp,he]
    exact z.property

#print axioms ret_affine_torsor_pull
end Positive

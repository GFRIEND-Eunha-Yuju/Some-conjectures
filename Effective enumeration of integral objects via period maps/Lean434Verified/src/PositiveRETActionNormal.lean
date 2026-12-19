import PositiveRETActionFactor
import PositiveRETNormalModel

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
set_option backward.isDefEq.respectTransparency false

theorem ret_action_normal {Y X T B : SchFT ℂ} {E G : Type} [TopologicalSpace E] [Group G]
    (r : Y ⟶ X) (p : T ⟶ Y) [Etale p.hom] [IsFinite p.hom]
    (f : E → X.ratPt) (e : resolvePull r f ≃ₜ T.ratPt)
    (v : T ⟶ B) [IsProper v.hom] (q : B ⟶ X) [IsFinite q.hom] (d : B.ratPt ≃ₜ E)
    (he : ∀ z, p.pt (e z) = z.val.1) (hv : v ≫ q = p ≫ r) (hl : IntegralLLP v.hom)
    (hd : ∀ t, d (v.pt t) = (e.symm t).val.2) (hb : ∀ x, f (d x) = q.pt x)
    (a : G → E → E) (hc : ∀ g, Continuous (a g)) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g h x, a (g * h) x = a g (a h x)) (hover : ∀ g x, f (a g x) = f x)
    (hfree : ∀ x g, a g x = x → g = 1)
    (htrans : ∀ x y, f x = f y → ∃ g, a g x = y) :
    ∃ b : G → (B ⟶ B), b 1 = 𝟙 B ∧ (∀ g h, b (g * h) = b h ≫ b g) ∧
      (∀ g, b g ≫ q = q) ∧ (∀ g, IsIso (b g)) ∧
      (∀ g x, d ((b g).pt x) = a g (d x)) ∧
      (∀ (x : B.ratPt) g, (b g).pt x = x → g = 1) ∧
      ∀ x y : B.ratPt, q.pt x = q.pt y → ∃ g, (b g).pt x = y := by
  let A : G → resolvePull r f → resolvePull r f := fun g z =>
    ⟨(z.val.1, a g z.val.2), z.property.trans (hover g _).symm⟩
  have hA (g : G) : Continuous (A g) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hc g).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have eA (g : G) (t : T.ratPt) : p.pt t = p.pt (e.symm.symm (A g (e.symm t))) := by
    change p.pt t = p.pt (e _)
    rw [he]
    exact (congrArg p.pt (e.apply_symm_apply t)).symm.trans (he (e.symm t))
  obtain ⟨u,b,_,_,_,hu,hb1,hbm,hbq,hv' ,hi⟩ :=
    ret_action_factor p r v q hl hv.symm e.symm A hA
      (fun z => Subtype.ext (Prod.ext rfl (h1 z.val.2)))
      (fun g h z => Subtype.ext (Prod.ext rfl (hm g h z.val.2))) eA
  have heq (g : G) (x : B.ratPt) : d ((b g).pt x) = a g (d x) := by
    have hconn := retFiber v (Sp.pt (.id ℂ)) x (resolveFiberFull v.hom hl x.val)
    obtain ⟨⟨t, ht⟩⟩ := (inferInstance :
      Nonempty ↥((v.pt : T.ratPt → B.ratPt) ⁻¹' {x}))
    change v.pt t = x at ht
    rw [← ht, ← SFT.pt_comp, hv', SFT.pt_comp, hd, hd, hu]

  refine ⟨b,hb1,hbm,hbq,hi,heq,?_,?_⟩
  · intro x g h
    exact hfree (d x) g ((heq g x).symm.trans (congrArg d h))
  · intro x y h
    obtain ⟨g,hg⟩ := htrans (d x) (d y) (by rw [hb, hb, h])
    exact ⟨g,d.injective ((heq g x).trans hg)⟩

#print axioms ret_action_normal
end Positive

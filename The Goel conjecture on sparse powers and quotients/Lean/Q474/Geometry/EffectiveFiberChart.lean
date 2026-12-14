import Q474.Geometry.FiberEquations

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP Q474.Decision.FieldCode
noncomputable section

variable {K : Type} [Field K] {X Y : SchFT K}
    (T : AP K) (e : T.obj ⟶ X) (p : Y ⟶ X)
    {s : Shape} (f : Y ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (j : Fin s.n)

theorem fiberChart_of_codes {ps : List (MvPolynomial (Fin T.n ⊕ Fin s.n) K)}
    (hc : Codes (equations ps) (fiberPred T (standardAP K s j) e p (standardMap K s j) f)) :
    FiberChart T e p (shapeEmbedding f hf) j ps := by
  intro F _ r t w hw
  have he := hc r (Sum.elim t w)
  rw [holds_equations] at he
  refine he.trans ?_
  unfold fiberPred
  constructor
  · rintro ⟨x,y,z,hp,hf',ht,hw'⟩
    refine ⟨x.val,z.val,x.property,ht.symm,congrArg Subtype.val hp,?_⟩
    have hr := ((standard_iff K s j (f.hom.pt z.val) w).mp
      ⟨y.val,congrArg Subtype.val hf'.symm,hw'.symm⟩).2
    rw [← Scheme.pt.pt_comp] at hr
    exact hr
  · rintro ⟨x,z,hx,ht,hp,hr⟩
    have hz : Y.π.pt z = Sp.pt r := by rw [← p.pt_over,hp,e.pt_over,hx]
    obtain ⟨y,hy,hw'⟩ := (standard_iff K s j (f.hom.pt z) w).mpr
      ⟨hw,by rw [← Scheme.pt.pt_comp]; exact hr⟩
    have hy' : (standardAP K s j).obj.π.pt y = Sp.pt r := by
      rw [← (standardMap K s j).pt_over,hy,f.pt_over,hz]
    exact ⟨⟨x,hx⟩,⟨y,hy'⟩,⟨z,hz⟩,Subtype.ext hp,Subtype.ext hy.symm,ht.symm,hw'.symm⟩

attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

set_option maxHeartbeats 1800000 in
theorem effective_fiber_chart :
    Can (EFIELD k, ESCH k U V, INPUT (D : AP k) (i : D.obj ⟶ U) (r : V ⟶ U)
      (a : Shape) (g : V ⟶ target a (base (Sp k))) (l : Fin a.n),
      ALL (hg : IsClosedImmersion g.hom),
      FIND ps, FiberChart D i r (shapeEmbedding g hg) l ps) := by
  eff_intro' k U V D i r a g l hg
  eff_obtain ps hp := fiber_equations k U V D (standardAP k a l) i r a (standardMap k a l) g hg
  all_goals try (eff; done)
  eff_use ps
  · eff
  exact fiberChart_of_codes D i r g hg l hp

end
end Q474.Geometry

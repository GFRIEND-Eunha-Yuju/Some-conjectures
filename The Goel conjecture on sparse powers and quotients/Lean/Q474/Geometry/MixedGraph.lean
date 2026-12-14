import Q474.Geometry.ProjectiveCode
import Q474.Geometry.StandardCode
import Q474.Decision.AtlasGraph

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof Q474.Decision Q474.Decision.FieldCode
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
  eppCoincides

variable {K : Type} [Field K] {X Y : SchFT K} {s : Shape}
    (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) (c : AGChart Y) (j : Fin s.n)

set_option maxHeartbeats 1600000 in
theorem mixed_graph (a : K) {ps : List (MvPolynomial (Fin c.P.n ⊕ Fin s.n) K)}
    {qs : List Poly}
    (hc : Codes (equations ps) (coincides c.P (standardAP K s j)
      (c.f ≫ p ≫ f) (standardMap K s j)))
    (h : EncodesPolys a (targetFirst ps) qs) :
    GraphEqs ((shapeEmbedding f hf).patch j) (atlasPatch c) p.hom a qs := by
  intro F _ _ x hx hu ys hl
  let b := shapeEmbedding f hf
  let w : Fin s.n → F := (b.patch j).ev x
  have hw : w j = 1 := ProjectiveEmbedding.patch_ev_self hu
  have hr : b.Rep x w := ProjectiveEmbedding.rep_patch hu
  obtain ⟨z,hz,hv⟩ := (standard_iff K s j (f.hom.pt x) w).mpr
    ⟨hw,by rw [← Scheme.pt.pt_comp]; exact hr⟩
  have hb : (standardAP K s j).obj.π.pt z = Sp.pt (algebraMap K F) := by
    rw [← (standardMap K s j).pt_over,hz,f.pt_over,hx]
  obtain ⟨v,rfl⟩ : ∃ v : Fin c.P.n → F, List.ofFn v = ys := by
    change ys.length = c.P.n at hl
    rw [← hl]
    exact ⟨_,List.ofFn_get ys⟩
  change (∀ q ∈ qs, Poly.eval q (algebraMap K F a) (List.ofFn w ++ List.ofFn v) = 0) ↔ _
  refine (h.graph_iff hc (algebraMap K F) v w).trans ?_
  simp only [coincides,Subtype.ext_iff,pt_val,comp_hom,Scheme.pt.pt_comp,
    Sum.elim_comp_inl,Sum.elim_comp_inr]
  constructor
  · rintro ⟨u,y,he,hu',hy⟩
    have heq : y.val = z := (standardAP K s j).pt_ext (y.property.trans hb.symm)
      (hy.symm.trans hv.symm)
    rw [heq,hz] at he
    letI := hf
    exact ⟨_,(Scheme.pt.mem_range_pt_iff ..).mp ⟨u.val,rfl⟩,f.hom.pt_injective he,
      congrArg List.ofFn ((atlasPatch_ev c u.val).trans hu'.symm)⟩
  · rintro ⟨y,hy,he,hc'⟩
    obtain ⟨u,rfl⟩ := (Scheme.pt.mem_range_pt_iff c.f.hom y).mpr hy
    have hp : c.P.obj.π.pt u = Sp.pt (algebraMap K F) := by
      rw [← c.f.pt_over,← p.pt_over,he,hx]
    refine ⟨⟨u,hp⟩,⟨z,hb⟩,?_,?_,hv.symm⟩
    · exact (congrArg f.hom.pt he).trans hz.symm
    · exact (List.ofFn_inj.mp hc').symm.trans (atlasPatch_ev c u)

theorem effective_coincides :
    Can (EFIELD k, ESCH k Z, INPUT (D E : AP k) (u : D.obj ⟶ Z) (v : E.obj ⟶ Z),
      FIND l, Codes (equations l) (coincides D E u v)) := by
  eff_intro' k Z D E u v
  eff_search
  · exact equations_coincides ..
  · eff
  · eff

set_option maxHeartbeats 1800000 in
theorem effective_mixed_graph :
    Can (ALL (k : Type) [Field k] [NumberField k] [ERep k], enumField k ⟶ₑ
      INPUT (a : k) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set k) = ⊤) (_ : Rational.Relation a rel),
      ESCH k U V, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k)))
        (r : V ⟶ U) (d : AGChart V) (i : Fin t.n),
      ALL (hg : IsClosedImmersion g.hom),
      FIND qs : List Poly, GraphEqs ((shapeEmbedding g hg).patch i) (atlasPatch d) r.hom a qs) := by
  eff_intro' k a rel hgen hr U V t g r d i hg
  eff_obtain ps hp := effective_coincides k (target t (base (Sp k))) d.P
    (standardAP k t i) (d.f ≫ r ≫ g) (standardMap k t i)
  all_goals try (eff; done)
  eff_obtain qs hq := effective_write_targetFirst k a rel hgen hr d.P.n t.n ps
  all_goals try (eff; done)
  eff_use qs
  · eff
  exact mixed_graph g hg r d i a hp hq

end
end Q474.Geometry

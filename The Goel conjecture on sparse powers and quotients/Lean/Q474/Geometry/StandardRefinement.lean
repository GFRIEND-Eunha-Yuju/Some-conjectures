import Q474.Geometry.StandardCode
import OAI.NumberTheory.EffectiveVojta.ProjectivePatches

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section

variable {K : Type} [Field K] {Y U V : SchFT K} {t : Shape}

set_option maxHeartbeats 2000000 in
theorem standard_refinement [IsIntegral Y.X] [Nonempty U.X]
    (i : U ⟶ Y) (hi : IsOpenImmersion i.hom)
    (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (j : Fin t.n) (hp : (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty) :
    ∃ (V : SchFT K) (u : V ⟶ U) (f : V ⟶ (standardAP K t j).obj),
      Nonempty V.X ∧ IsOpenImmersion u.hom ∧ u ≫ i ≫ g = f ≫ standardMap K t j := by
  let P := (shapeEmbedding g hg).patch j
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := nonempty_preirreducible_inter i.hom.opensRange.isOpen
    P.U.isOpen (Set.range_nonempty i.hom) hp
  obtain ⟨c,hc,hle⟩ := AGChart.exists_small (X := U) (U := i.hom ⁻¹ᵁ P.U) (x := x) hx
  obtain ⟨z,hz⟩ := (show x ∈ Set.range c.f.hom from hc)
  let y : (target t (base (Sp K))).X.pt c.P.eqns.Ring := ⟨(c.f ≫ i ≫ g).hom⟩
  let a := (vectorMap t (base (Sp K))).pt y
  have ha : PSpace.InChart a (t.enum.symm j) := by
    intro b _
    exact hle (show c.f.hom b ∈ c.U from Set.mem_range_self b)
  let w := PSpace.normVec (t.enum.symm j) a ∘ t.enum.symm
  have hw : PSpace.Rep a (w ∘ t.enum) := by
    simpa only [w,Function.comp_def,Equiv.symm_apply_apply] using ha.rep
  obtain ⟨p,he,_⟩ := (standard_iff K t j y w).mpr ⟨ha.normVec_self,hw⟩
  have eq : p.hom ≫ (standardMap K t j).hom = (c.f ≫ i ≫ g).hom :=
    congrArg Scheme.pt.hom he
  have hbase : p.hom ≫ (standardAP K t j).obj.π = c.P.obj.π := by
    rw [← (standardMap K t j).over,← Category.assoc,eq,(c.f ≫ i ≫ g).over]
  exact ⟨c.P.obj,c.f,⟨p.hom,hbase⟩,⟨z⟩,inferInstance,SFT.Hom.ext eq.symm⟩

theorem standard_refinement_eval (i : U ⟶ Y)
    (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (j : Fin t.n) (u : V ⟶ U) (f : V ⟶ (standardAP K t j).obj)
    (eq : u ≫ i ≫ g = f ≫ standardMap K t j)
    {F : Type} [Field F] (x : V.X.pt F) :
    (i.hom.pt (u.hom.pt x)).support ∈ ((shapeEmbedding g hg).patch j).U ∧
      ((shapeEmbedding g hg).patch j).ev (i.hom.pt (u.hom.pt x)) =
        (standardAP K t j).atPt (f.hom.pt x) := by
  have h : (standardMap K t j).hom.pt (f.hom.pt x) = g.hom.pt (i.hom.pt (u.hom.pt x)) := by
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,← Scheme.pt.pt_comp]
    exact congrArg (fun a : V ⟶ target t (base (Sp K)) => a.hom.pt x) eq.symm
  obtain ⟨hj,hr⟩ := (standard_iff K t j (g.hom.pt (i.hom.pt (u.hom.pt x))) _).mp
    ⟨f.hom.pt x,h,rfl⟩
  rw [← Scheme.pt.pt_comp] at hr
  exact ProjectiveEmbedding.patch_iff.mpr ⟨hr,hj⟩

end
end Q474.Geometry


import Q474.Geometry.TupleAt

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

set_option maxHeartbeats 1800000 in
theorem polynomial_tuple_iff {K : Type} [Field K] {Y : SchFT K} {t s : Shape}
    (g : Y ⟶ target t (base (Sp K))) (f : Y ⟶ target s (base (Sp K)))
    (j : Fin t.n) (w : Fin s.n → MvPolynomial (Fin t.n) K) (hg : IsClosedImmersion g.hom) :
    PolynomialTuple ((shapeEmbedding g hg).patch j)
      (fun i => (f.hom ≫ prod.snd).rawMap (PSpace.X (s.enum.symm i))) w ↔
      ∀ i, tupleAt g f j w i := by
  constructor
  · intro h i F _ _ ρ x z y hz hy
    letI := ρ.toAlgebra
    obtain ⟨hj,hr⟩ := (standard_iff K t j (g.hom.pt x.val) _).mp
      ⟨z.val,congrArg Subtype.val hz.symm,rfl⟩
    rw [← Scheme.pt.pt_comp] at hr
    obtain ⟨hu,he⟩ := (ProjectiveEmbedding.patch_iff (e := shapeEmbedding g hg)
      (x := x.val) (i := j) (u := (standardAP K t j).atPt z.val)).mpr ⟨hr,hj⟩
    obtain ⟨hi,hb⟩ := (standard_iff K s i (f.hom.pt x.val) _).mp
      ⟨y.val,congrArg Subtype.val hy.symm,rfl⟩
    rw [← Scheme.pt.pt_comp] at hb
    apply (tuple_scale_iff f x.val i ((standardAP K s i).atPt y.val)
      (fun k => (w k).eval₂ ρ ((standardAP K t j).atPt z.val)) hi hb).mp
    have e := h x.val x.property hu
    rw [he] at e
    exact e
  · intro h F _ _ x hx hu
    let a := ((shapeEmbedding g hg).patch j).ev x
    obtain ⟨z,hz,he⟩ := (standard_iff K t j (g.hom.pt x) a).mpr
      ⟨ProjectiveEmbedding.patch_ev_self hu,by
        rw [← Scheme.pt.pt_comp]; exact ProjectiveEmbedding.rep_patch hu⟩
    obtain ⟨k,hk⟩ := PSpace.exists_inChart ((f.hom ≫ prod.snd).pt x)
    let b := PSpace.normVec k ((f.hom ≫ prod.snd).pt x) ∘ s.enum.symm
    obtain ⟨hb,_⟩ := (rep_iff s ((f.hom ≫ prod.snd).pt x) b).mp ⟨k,hk,rfl⟩
    have hi : b (s.enum k) = 1 := by simpa [b] using hk.normVec_self
    obtain ⟨y,hy,he'⟩ := (standard_iff K s (s.enum k) (f.hom.pt x) b).mpr
      ⟨hi,by rw [← Scheme.pt.pt_comp]; exact hb⟩
    have hd := tupleAt_field g f j w (s.enum k) (h _) (algebraMap K F) x hx z y hz.symm hy.symm
    rw [he,he'] at hd
    exact (tuple_scale_iff f x (s.enum k) b
      (fun k => (w k).eval₂ (algebraMap K F) a) hi hb).mpr hd

set_option maxHeartbeats 2500000 in
theorem semi_polynomial_tuple :
    Can (EFIELD K, ESCH K Y, INPUT (t s : Shape)
      (g : Y ⟶ target t (base (Sp K))) (f : Y ⟶ target s (base (Sp K)))
      (j : Fin t.n) (w : Fin s.n → MvPolynomial (Fin t.n) K),
      ALL hg : IsClosedImmersion g.hom, semi (PolynomialTuple ((shapeEmbedding g hg).patch j)
        (fun i => (f.hom ≫ prod.snd).rawMap (PSpace.X (s.enum.symm i))) w)) := by
  eff_intro' K Y t s g f j w hg
  rw [polynomial_tuple_iff]
  unfold tupleAt
  eff

end
end Q474.Geometry

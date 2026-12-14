import Q474.Geometry.PolynomialHeight
import Q474.Geometry.ThreeSlices
import Q474.Geometry.SegreTuple

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Filter
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] IsProjective.isProper

private theorem renumber_generators {X : Scheme.{0}} {L : X.Line}
    {ι : Type} [Finite ι] (r : ι → X.Raw) (hr : L.Generates r) :
    ∃ (n : ℕ) (u : Fin n → X.Raw), L.Generates u := by
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨_,r ∘ e.symm,fun i => hr.reg _,?_⟩
  intro x
  obtain ⟨i,hi⟩ := hr.exists_isUnit x
  exact ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi⟩

set_option maxHeartbeats 3600000 in
theorem polynomialHeight_complete : HeightComplete polynomialHeightCert := by
  intro K _ _ a rel hgen ha hr X Y p s f hf J hx hy hs hp he nc big
  let φ := p.hom ≫ (shapeEmbedding f hf).j
  let L := OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support
  let N := φ.lineMap (PSpace.O1 s.I)
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨d,hd,_,hA⟩ := ((eventually_gt_atTop 0).and (big.eventually_eff_big N⁻¹)).exists
  rw [← div_eq_mul_inv] at hA
  obtain ⟨B,hB⟩ := IsProjective.exists_isAmple Y.π
  obtain ⟨k,hk,hm⟩ := ((hB.eventually_globallyGenerated_mul L).and
    hB.eventually_globallyGenerated).exists
  rw [mul_comm] at hk
  obtain ⟨I,hI,r₀,h₀⟩ := hk.exists_generates
  obtain ⟨U,hU,u₀,h₁⟩ := hm.exists_generates
  obtain ⟨n,r,hrg⟩ := renumber_generators r₀ h₀
  obtain ⟨m,u,hug⟩ := renumber_generators u₀ h₁
  let w := fun i => φ.rawMap (PSpace.X (s.enum.symm i))
  have hw : N.Generates w := by
    refine ⟨fun i => (PSpace.generates_pull_X φ).reg _,?_⟩
    intro y
    obtain ⟨i,hi⟩ := (PSpace.generates_pull_X φ).exists_isUnit y
    exact ⟨s.enum i,by simpa only [w,Equiv.symm_apply_apply] using hi⟩
  obtain ⟨l,q,e,ρ,hz⟩ := segre_tuple Y r u w hrg hug hw
  obtain ⟨t,g,hg,rfl⟩ := shape_of_embedding (X := Y) e
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.X)
  obtain ⟨Q,hQ,hyQ⟩ := (shapeEmbedding g hg).patches_cover y
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hQ
  obtain ⟨b,c,v,hb,hc,hv⟩ := three_slices (e := shapeEmbedding g hg) j q r u w ρ hz
  obtain ⟨H,G,code⟩ := orderedCodes_exists a rel hgen hr d b c v
  exact ⟨t,g,hg,j,d,H,G,⟨y,hyQ⟩,hy,hs,hp,nc,hd,hA,_,n,m,r,u,b,c,v,hrg,hug,hb,hc,hv,code⟩

end
end Q474.Geometry

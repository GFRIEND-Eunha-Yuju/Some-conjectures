import TestKlt50Window

/-! # The exceptional comparison on the smooth part of the base

Principalize the rational section on an irreducible affine neighbourhood of
the given smooth point. We use the resulting tower only as a dominating
space, not as an extra hypothesis on the specified resolution. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.TheoremSix.FibreModification
open private test_neighbourhood from ResolutionTest
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 7800
namespace Positive.TheoremSix.Comparison50
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {u : I ⟶ Sp ℂ} {P : Resolution.Model u}
    {p : P.Y ⟶ X} {s : (Sp ℂ).pt ℂ}

/-- Use any proper dominating space over an open window. The source of
comparison need not have a global map to the window. -/
theorem dominated_window (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} (j : A ⟶ X) [IsOpenImmersion j] (x : π.An s) (hx : x.val.support ∈ range j)
    {Z : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    (e : C(Z,P.π.An s)) (g : C(Z,(j ≫ π).An s))
    (fa : ∀ z, p.an hp.over (e z) = j.an (π' := π) rfl (g z))
    (pr : IsProperMap g) (conn : ∀ y, _root_.IsConnected (g ⁻¹' {y}))
    (hi : ∀ z, Function.Injective (FundamentalGroup.map g z)) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  let B := p ⁻¹ᵁ j.opensRange
  have := IsQuasiProjective.isSeparated P.π
  have := smooth_lpc (B.ι ≫ P.π) s
  let f : C(P.π.An s,π.An s) := ⟨p.an hp.over,p.continuous_an hp.over⟩
  let a : C((j ≫ π).An s,π.An s) := ⟨j.an rfl,j.continuous_an rfl⟩
  let b : C((B.ι ≫ P.π).An s,P.π.An s) := ⟨B.ι.an rfl,B.ι.continuous_an rfl⟩
  have hr : range b = f ⁻¹' range a := by
    change range (B.ι.an (s := s) (π' := P.π) rfl) = f ⁻¹' range (j.an (s := s) (π' := π) rfl)
    rw [B.ι.range_an_support,j.range_an_support,B.range_ι]
    rfl
  obtain ⟨op,_,_,_,inj,den⟩ := analytic_resolution hp s hd
  refine window f a b (j.isOpenEmbedding_an rfl).isEmbedding (B.ι.isOpenEmbedding_an rfl)
    hr (locus i π s) op den inj ?_ e g fa pr conn hi
    ((j.mem_range_an rfl x).mpr hx)
  intro y
  let R := B.ι ⁻¹' range P.j
  have ho : IsOpen R := P.j.isOpenEmbedding.isOpen_range.preimage B.ι.continuous
  have hD : Dense R := (show Dense (range P.j) from P.dense).preimage B.ι.isOpenMap
  have eq : f.comp b ⁻¹' locus i π s = (B.ι ≫ P.π).anSupport s ⁻¹' R := by
    ext v
    change v.val.support ∈ B.ι ⁻¹' (p ⁻¹' range i) ↔ v.val.support ∈ B.ι ⁻¹' range P.j
    rw [hp.preimage]
  rw [eq]
  obtain ⟨W,o,h,_,sc,c⟩ := punctured_charts ho hD y univ_mem
  exact ⟨W,o,h,sc,c⟩

private theorem affine_window (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} [IsAffine A] [IrreducibleSpace A] (j : A ⟶ X)
    [IsOpenImmersion j] [Smooth (j ≫ π)] (x : π.An s) (hx : x.val.support ∈ range j) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  have := hp.projective
  let U := j ⁻¹ᵁ i.opensRange
  have : Nonempty U.toScheme := by
    obtain ⟨y,hy⟩ := ((show Dense (range i) from hd).preimage j.isOpenMap).nonempty
    exact ⟨⟨y,hy⟩⟩
  have sub : range (U.ι ≫ j) ⊆ range i := by
    rintro _ ⟨y,rfl⟩
    exact y.2
  let k := IsOpenImmersion.lift i (U.ι ≫ j) sub
  have ek : (k ≫ P.j) ≫ p = U.ι ≫ j := by
    rw [Category.assoc,hp.comm]
    exact IsOpenImmersion.lift_fac ..
  obtain ⟨Z,t,d,ht,sm,sq⟩ := resolve_projective_section (j ≫ π) j p U.ι (k ≫ P.j) ek
  have := ht.proper
  have : IsQuasiProjective (j ≫ π) := IsQuasiProjective.of_affine _
  have := IsQuasiProjective.isSeparated (j ≫ π)
  have wd : d ≫ P.π = t ≫ j ≫ π := by rw [← hp.over,← Category.assoc,sq,Category.assoc]
  have := smooth_lpc (t ≫ j ≫ π) s
  let e : C((t ≫ j ≫ π).An s,P.π.An s) := ⟨d.an wd,d.continuous_an wd⟩
  let g : C((t ≫ j ≫ π).An s,(j ≫ π).An s) := ⟨t.an rfl,t.continuous_an rfl⟩
  obtain ⟨conn,hi⟩ := ht.comparison (π := j ≫ π) rfl s
  refine dominated_window hp hd j x hx e g ?_ (t.isProperMap_an rfl) conn hi
  intro z
  apply Subtype.ext
  change p.pt (d.pt z.val) = j.pt (t.pt z.val)
  rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,sq]

/-- For every resolution, even when its centre meets the smooth locus, the
fibre over a smooth point is connected and every fibre loop dies upstairs. -/
theorem smooth_fibre (hp : P.Resolves i π p) (hd : DenseRange i)
    (x : π.An s) (hx : x.val.support ∈ π.smoothLocus) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  have sm : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun z _ ↦ z.property
  let y : π.smoothLocus.toScheme := ⟨x.val.support,hx⟩
  obtain ⟨A,hy,_,af,irr⟩ := test_neighbourhood (π.smoothLocus.ι ≫ π) y
    (show y ∈ (⊤ : π.smoothLocus.toScheme.Opens) from trivial)
  have sc : Smooth ((A.ι ≫ π.smoothLocus.ι) ≫ π) := by rw [Category.assoc]; infer_instance
  exact affine_window hp hd (A.ι ≫ π.smoothLocus.ι) x ⟨⟨y,hy⟩,rfl⟩

/-- Full exceptional comparison over a smooth base. No normality, specified
factorization into blowups or hypothesis on exceptional fibres is needed. -/
theorem comparison_of_smooth [Smooth π] (hp : P.Resolves i π p) (hd : DenseRange i) :
    ExceptionalComparison i hp.over s := by
  apply (exceptionalComparison_iff_fibre_loops hp hd).mpr
  intro x _
  apply smooth_fibre hp hd
  rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth π)]
  trivial

#print axioms smooth_fibre
#print axioms comparison_of_smooth
end Positive.TheoremSix.Comparison50

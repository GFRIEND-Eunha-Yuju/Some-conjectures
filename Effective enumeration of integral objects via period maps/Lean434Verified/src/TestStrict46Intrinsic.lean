import TestStrict46Frames
import GenusIsolatedTransfer40
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open CategoryTheory.Limits Frame44 Whole Part.Arrows
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}

/-- Reuse the *same* scheme and modification in Part, without requiring a
map to a fixed ambient resolution. Only the parameterization of the open
changes in the companion model over the reduction. -/
structure Intrinsic (I : ComplexAtlas B) where
  P : Resolution.Model (I.reduced.obj.π.smoothLocus.ι ≫ I.reduced.obj.π)
  p : P.Y ⟶ I.reduced.obj.X
  hp : P.Resolves I.reduced.obj.π.smoothLocus.ι I.reduced.obj.π p
  A : Part I I (𝟙 I.obj) hp
  regular : A.U = I.obj.π.smoothLocus

private theorem smooth_preimage {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e]
    (π : Y ⟶ Sp ℂ) [LocallyOfFinitePresentation π] :
    e ⁻¹ᵁ π.smoothLocus = (e ≫ π).smoothLocus := by
  ext x
  change e x ∈ π.smoothLocus ↔ x ∈ (e ≫ π).smoothLocus
  rw [smooth_at_image,Scheme.Hom.mem_smoothLocus]
  exact ⟨fun h ↦ h.formal,fun h ↦ ⟨(e ≫ π).fpAt _,h⟩⟩

private theorem smooth_congr {X : Scheme.{0}} {f g : X ⟶ Sp ℂ}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by subst g; rfl

private theorem reduce_open [AlgebraicGeometry.IsReduced I.obj.X] :
    ∃ (g : I.obj ⟶ I.reduced.obj), IsIso g.hom ∧ g ≫ I.reductionObj = 𝟙 I.obj ∧
      (g.hom ⁻¹ᵁ I.reduced.obj.π.smoothLocus = I.obj.π.smoothLocus) ∧
      ∃ e : I.reduced.obj.π.smoothLocus.toScheme ≅ I.obj.π.smoothLocus.toScheme,
        e.hom ≫ I.obj.π.smoothLocus.ι = I.reduced.obj.π.smoothLocus.ι ≫ I.reductionObj.hom := by
  have : IsFinite (SFT.Hom.hom (𝟙 I.obj)) := inferInstanceAs (IsFinite (𝟙 I.obj.X))
  obtain ⟨g,_,hg,_⟩ := factor_finite (I := I) (J := I) (𝟙 I.obj)
  let r := I.reductionObj.hom
  have rg : g.hom ≫ r = 𝟙 _ := congrArg SFT.Hom.hom hg
  have gr : r ≫ g.hom = 𝟙 _ := by rw [← cancel_mono r,Category.assoc,rg,Category.comp_id,Category.id_comp]
  have : IsIso g.hom := ⟨r,rg,gr⟩
  have : IsIso r := ⟨g.hom,gr,rg⟩
  have a : g.hom ⁻¹ᵁ I.reduced.obj.π.smoothLocus = I.obj.π.smoothLocus := (smooth_preimage _ _).trans (smooth_congr g.over)
  have b : r ⁻¹ᵁ I.obj.π.smoothLocus = I.reduced.obj.π.smoothLocus := smooth_preimage r _
  let U := I.obj.π.smoothLocus
  let V := I.reduced.obj.π.smoothLocus
  let u := IsOpenImmersion.lift U.ι (V.ι ≫ r) (by
    rw [U.range_ι]; rintro _ ⟨x,rfl⟩; change x.val ∈ r ⁻¹ᵁ I.obj.π.smoothLocus; rw [b]; exact x.property)
  let v := IsOpenImmersion.lift V.ι (U.ι ≫ g.hom) (by
    rw [V.range_ι]; rintro _ ⟨x,rfl⟩; change x.val ∈ g.hom ⁻¹ᵁ I.reduced.obj.π.smoothLocus; rw [a]; exact x.property)
  have hu : u ≫ U.ι = V.ι ≫ r := IsOpenImmersion.lift_fac ..
  have hv : v ≫ V.ι = U.ι ≫ g.hom := IsOpenImmersion.lift_fac ..
  refine ⟨g,inferInstance,hg,a,⟨u,v,?_,?_⟩,hu⟩
  · rw [← cancel_mono V.ι,Category.assoc,hv,← Category.assoc,hu,Category.assoc,gr,Category.comp_id,Category.id_comp]
  · rw [← cancel_mono U.ι,Category.assoc,hu,← Category.assoc,hv,Category.assoc,rg,Category.comp_id,Category.id_comp]

/-- Every resolution of the node over its intrinsic smooth locus can be
used, including ones which do not dominate the ambient resolution. -/
def ofModel [AlgebraicGeometry.IsReduced I.obj.X]
    {N : Resolution.Model (I.obj.π.smoothLocus.ι ≫ I.obj.π)} {q : N.Y ⟶ I.obj.X}
    (hq : N.Resolves I.obj.π.smoothLocus.ι I.obj.π q) : Intrinsic I := by
  let g := (reduce_open (I := I)).choose
  have hg := (reduce_open (I := I)).choose_spec
  have gi : IsIso g.hom := hg.1
  have gr : g.hom ≫ I.reductionObj.hom = 𝟙 _ := congrArg SFT.Hom.hom hg.2.1
  have rg : I.reductionObj.hom ≫ g.hom = 𝟙 _ := by
    rw [← cancel_mono I.reductionObj.hom,Category.assoc,gr,Category.comp_id,Category.id_comp]
  let e := hg.2.2.2.choose
  have he : e.hom ≫ I.obj.π.smoothLocus.ι = I.reduced.obj.π.smoothLocus.ι ≫ I.reductionObj.hom := hg.2.2.2.choose_spec
  have eq : range (e.hom ≫ N.j) = range N.j := by
    ext x; constructor
    · rintro ⟨z,rfl⟩; exact ⟨e.hom z,rfl⟩
    · rintro ⟨z,rfl⟩; refine ⟨e.inv z,?_⟩; rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id_assoc]
  let P : Resolution.Model (I.reduced.obj.π.smoothLocus.ι ≫ I.reduced.obj.π) := {
    Y := N.Y, π := N.π, j := e.hom ≫ N.j, n := N.n, V := N.V, snc := N.snc,
    irreducible := N.irreducible, range := fun x ↦ by rw [eq]; exact N.range x,
    dense := by rw [DenseRange,eq]; exact N.dense,
    «over» := by rw [Category.assoc,N.over,← Category.assoc,he,Category.assoc,I.reductionObj.over] }
  have := hq.projective
  have hp : P.Resolves I.reduced.obj.π.smoothLocus.ι I.reduced.obj.π (q ≫ g.hom) := by
    apply P.resolves_of
    · rw [Category.assoc,g.over]; exact hq.over
    · change (e.hom ≫ N.j) ≫ q ≫ g.hom = _
      rw [← Category.assoc,Category.assoc e.hom,hq.comm,he,Category.assoc,rg,Category.comp_id]
    · change _ ⊆ range (e.hom ≫ N.j)
      rw [eq,← hq.preimage,I.obj.π.smoothLocus.range_ι,I.reduced.obj.π.smoothLocus.range_ι]
      intro y hy
      change q y ∈ I.obj.π.smoothLocus
      exact (congrArg (fun U : I.obj.X.Opens ↦ q y ∈ U) hg.2.2.1).mp hy
  have hd : DenseRange I.obj.π.smoothLocus.ι := by
    rw [DenseRange,I.obj.π.smoothLocus.range_ι]; exact I.obj.π.dense_smoothLocus_of_perfectField
  exact ⟨P,_,hp,⟨g,inferInstance,hg.2.1,I.obj.π.smoothLocus,by rw [hg.2.2.1,inf_idem],hd,N,q,𝟙 N.Y,hq,
    surjective_of_resolves hq hd,Category.id_comp _,Category.id_comp _⟩,rfl⟩

end Positive.TheoremSix.Isolated.Strict46

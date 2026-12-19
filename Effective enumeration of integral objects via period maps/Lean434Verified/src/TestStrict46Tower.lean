import TestStrict46Blowup
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open TopologicalSpace Set AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Positive Positive.Resolved
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46

variable {X Y : Scheme.{0}} {B : Atlas (Sp ℂ)} {I : ComplexAtlas B}
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme

/-- The intermediate object is not required to be smooth. In particular,
iteration here is an actual sequence of projective modifications, not
an assumption about the output of an unspecified resolution algorithm. -/
structure Stage (I : ComplexAtlas B) where
  Y : Scheme.{0}
  p : Y ⟶ I.obj.X
  [proj : IsProjective p]
  [qp : IsQuasiProjective (p ≫ I.obj.π)]
  j : I.obj.π.smoothLocus.toScheme ⟶ Y
  [op : IsOpenImmersion j]
  comm : j ≫ p = I.obj.π.smoothLocus.ι
  preimage : p ⁻¹' range I.obj.π.smoothLocus.ι = range j
  dense : DenseRange j
  cart : Cartesian B p

attribute [instance] Stage.proj Stage.qp Stage.op

namespace Stage
variable (A : Stage I)

def initial (I : ComplexAtlas B) [IsAffine B.U] [AlgebraicGeometry.IsReduced I.obj.X] : Stage I := by
  have : IsSFT I.obj.π := I.objFT
  have : IsQuasiProjective I.obj.π := IsQuasiProjective.of_affine _
  exact { Y := I.obj.X, p := 𝟙 _, proj := IsProjective.of_isClosedImmersion _,
          qp := by rw [Category.id_comp]; infer_instance
          j := I.obj.π.smoothLocus.ι, comm := Category.comp_id _, preimage := rfl
          dense := by rw [DenseRange,I.obj.π.smoothLocus.range_ι]; exact I.obj.π.dense_smoothLocus_of_perfectField
          cart := Cartesian.start B }

/-- Lifting the old open preserves density even when the centre is not
regular: the exceptional Cartier divisor has dense complement. -/
theorem lift_dense {K : A.Y.IdealSheafData} {p : Y ⟶ A.Y} (h : K.IsBlowup p) :
    Dense (p ⁻¹' range A.j) := by
  let U := K.support.compl
  have := h.isIso_restrict U (fun _ hx ↦ hx)
  let V := p ⁻¹ᵁ U
  have dv : DenseRange V.ι := by
    rw [DenseRange,V.range_ι]
    have hd := h.isCartier.dense_compl
    rw [support_comap] at hd
    exact hd
  have : IsOpenImmersion (V.ι ≫ p) := by
    rw [← morphismRestrict_ι]; infer_instance
  have hd : Dense ((V.ι ≫ p) ⁻¹' range A.j) := Dense.preimage A.dense (V.ι ≫ p).isOpenMap
  apply (dv.comp (f := (Subtype.val : ↥((V.ι ≫ p) ⁻¹' range A.j) → _))
    hd.denseRange_val V.ι.continuous).mono
  rintro _ ⟨z,rfl⟩
  exact z.property

/-- Blow up the reduced singular locus of this stage. -/
noncomputable def nextStage : Stage I := by
  have := IsQuasiProjective.locallyOfFiniteType (A.p ≫ I.obj.π)
  have := LocallyOfFiniteType.isLocallyNoetherian (A.p ≫ I.obj.π)
  let K := vanishingIdeal (A.p ≫ I.obj.π).smoothLocus.compl
  have hk := K.isBlowup_π
  have avoid (x) (hx : x ∈ A.j.opensRange) : x ∉ K.support := by
    obtain ⟨u,rfl⟩ := hx
    have e : A.j ≫ A.p ≫ I.obj.π = I.obj.π.smoothLocus.ι ≫ I.obj.π := by
      rw [← Category.assoc,A.comm]
    have k : A.j u ∈ (A.p ≫ I.obj.π).smoothLocus := by
      rw [smooth_at_image,e,← smooth_at_image]; exact u.property
    change A.j u ∉ (K.support : Set A.Y)
    rw [show (K.support : Set A.Y) = _ from coe_support_vanishingIdeal _]
    exact fun h ↦ h k
  have := hk.isIso_restrict A.j.opensRange avoid
  let i := A.j.isoOpensRange.hom ≫ inv (K.π ∣_ A.j.opensRange)
  let U := K.π ⁻¹ᵁ A.j.opensRange
  have lift : (i ≫ U.ι) ≫ K.π = A.j := by
    unfold i U
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,A.j.isoOpensRange_hom_ι]
  have e : range (i ≫ U.ι) = K.π ⁻¹' range A.j := by
    change range (U.ι ∘ i) = _
    rw [range_comp,i.surjective.range_eq,image_univ,U.range_ι]; rfl
  have := hk.isProjective K.fg (A.p ≫ I.obj.π)
  exact { Y := K.blowup, p := K.π ≫ A.p, proj := IsProjective.comp _ _
          qp := by rw [Category.assoc]; exact hk.isQuasiProjective_comp K.fg _
          j := i ≫ U.ι, comm := by rw [← Category.assoc,lift,A.comm]
          preimage := by rw [e,← A.preimage]; rfl
          dense := by rw [DenseRange,e]; exact A.lift_dense hk
          cart := Cartesian.blow_singular I A.cart hk }

/-- Every stage is defined. There is no termination claim here. -/
def tower (I : ComplexAtlas B) [IsAffine B.U] [AlgebraicGeometry.IsReduced I.obj.X] : ℕ → Stage I
  | 0 => initial I
  | n+1 => (tower I n).nextStage

/-- A stopping test involving only geometry of the exceptional set, with
no choices of lifts, no action fields and no irreducibility requirement. -/
def Ready : Prop := ∃ (n : ℕ) (V : Fin n → A.Y.IdealSheafData), (A.p ≫ I.obj.π).SNC V ∧
    ∀ y, y ∈ range A.j ↔ ∀ i, y ∉ (V i).support

theorem not_ready [AlgebraicGeometry.IsReduced I.obj.X] (bad : AllBad I) : ¬ A.Ready := by
  rintro ⟨n,V,snc,hr⟩
  have := IsQuasiProjective.locallyOfFiniteType (A.p ≫ I.obj.π)
  have : IsSFT I.obj.π := I.objFT
  have := IsProjective.isProper A.p
  have := QuasiCompact.compactSpace_of_compactSpace (A.p ≫ I.obj.π)
  obtain ⟨m,E,_,h,ir,split⟩ := snc.split
  let N : Resolution.Model (I.obj.π.smoothLocus.ι ≫ I.obj.π) := {
    Y := A.Y, π := A.p ≫ I.obj.π, j := A.j, «over» := by rw [← Category.assoc,A.comm]
    dense := A.dense, n := m, V := E, snc := h, irreducible := ir,
    range := fun y ↦ (hr y).trans (split.forall_notMem y) }
  have hp : N.Resolves I.obj.π.smoothLocus.ι I.obj.π A.p := N.resolves_of rfl A.comm A.preimage.le
  exact bad.excludes hp A.cart

end Stage
end Positive.TheoremSix.Isolated.Strict46

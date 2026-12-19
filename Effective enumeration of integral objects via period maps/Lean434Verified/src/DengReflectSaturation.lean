import DengVBAlgebraize
import DengDetExtension

/-! # Reflecting saturated inclusions through analytification

The comparisons below are the actual semilinear stalk maps, with `IsBC` on
both ends of the arrow. The quotient comparison is constructed, not assumed.
Faithful flatness reflects cancellation at the support of each complex point.
To reach nonclosed points, spread vanishing of the kernel and surjectivity
onto the coherent saturation separately. No local freeness of the quotient
or injectivity on residue fibres is needed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.ReflectSaturation
open TorsionDet

section Flat
variable {R S E H : Type} [CommRing R] [CommRing S]
    [AddCommGroup E] [Module R E] [AddCommGroup H] [Module S H]
    {σ : R →+* S} {w : E →ₛₗ[σ] H}

/-- Faithful flatness makes the unit of extension of scalars injective,
even for a module of relations or a nonfree quotient. -/
theorem comparison_injective (hσ : σ.FaithfullyFlat) (hw : IsBC σ w) : Injective w := by
  let : Algebra R S := σ.toAlgebra
  let : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hσ
  have e : IsBC (M := E) (N := H) (algebraMap R S) w := hw
  intro x y h
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) E
  apply e.equiv.injective
  exact (e.equiv_apply x).trans (h.trans (e.equiv_apply y).symm)

/-- Flatness carries a regular scalar to a regular scalar. Faithfulness
then reflects cancellation on the module; neither ring must be a domain. -/
theorem torsionFree_of_comparison (hσ : σ.FaithfullyFlat) (hw : IsBC σ w)
    (ht : Module.IsTorsionFree S H) : Module.IsTorsionFree R E := by
  let : Algebra R S := σ.toAlgebra
  let : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hσ
  constructor
  intro r hr
  have left : IsLeftRegular (σ r) := by
    intro a b hab
    apply (hr.isSMulRegular (M := S))
    change r • a = r • b
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hab
  have reg : IsRegular (σ r) := by
    refine ⟨left, fun a b hab ↦ left ?_⟩
    change σ r * a = σ r * b
    rw [mul_comm _ a, mul_comm _ b]
    exact hab
  intro a b hab
  apply comparison_injective hσ hw
  apply (reg.isSMulRegular (M := H))
  simpa only [map_smulₛₗ] using congrArg w (show r • a = r • b from hab)

end Flat

variable {Y : SchFT ℂ}
variable {M N : ModSh.{0,0,0} Y.X.𝒪} {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {u : ModSh.Map (Y.π.anHolMap cxPt) M F}

/-- The comparison with the holomorphic local ring, not just the intermediate
analytic structure sheaf. -/
theorem faithfullyFlat [Smooth Y.π] (p : Y.ratPt) : ((Y.π.anHolMap cxPt) p).FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _ (Y.π.faithfullyFlat_anOs p)
    (RingHom.FaithfullyFlat.of_bijective (Y.π.bijective_anHol p))

section Quotient
variable (hu : u.IsBC) (v : ModSh.Map (Y.π.anHolMap cxPt) N G) (j : M.Hom N)

/-- The induced map to the quotient by the actual analytic image. -/
def quotientMap : ModSh.Map (Y.π.anHolMap cxPt) j.range.quotient (hu.baseChange v j).range.quotient where
  stalk p := (j.range p.val.support).liftQ ((v.postcomp (hu.baseChange v j).range.mkQ) p) (by
    rintro _ ⟨z,rfl⟩
    change (hu.baseChange v j).range.mkQ p (v p (j p.val.support z)) = 0
    refine (congrArg ((hu.baseChange v j).range.mkQ p) (hu.baseChange_apply v j p z).symm).trans ?_
    exact (Submodule.Quotient.mk_eq_zero ((hu.baseChange v j).range p)).mpr ⟨_,rfl⟩)
  good := by
    apply ((TopSite.map (Y.π.anSupport cxPt)).pull_map j.range.mkQ.good).of_surjective
      (fun p ↦ j.range.mkQ_surjective p.val.support)
    exact (v.postcomp (hu.baseChange v j).range.mkQ).good

/-- Right exactness gives genuine base change for this quotient map. -/
theorem quotientMap_isBC (hv : v.IsBC) : (quotientMap hu v j).IsBC := by
  intro p
  apply IsBC.of_right_exact (j p.val.support) (j.range.mkQ p.val.support)
    (hu.baseChange v j p) ((hu.baseChange v j).range.mkQ p) (u p) (v p)
    (quotientMap hu v j p) (hu.baseChange_apply v j p) (fun _ ↦ rfl)
    (LinearMap.exact_map_mkQ_range _) (j.range.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _) ((hu.baseChange v j).range.mkQ_surjective _) (hu p) (hv p)

variable [Smooth Y.π]

/-- Membership in the image can be tested after analytifying an algebraic germ. -/
theorem mem_range_iff (hv : v.IsBC) (p : Y.ratPt) (z : N p.val.support) :
    v p z ∈ (hu.baseChange v j).range p ↔ z ∈ j.range p.val.support := by
  have inj := comparison_injective (faithfullyFlat p) (quotientMap_isBC hu v j hv p)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero]
  exact map_eq_zero_iff (quotientMap hu v j p) inj (x := j.range.mkQ p.val.support z)

/-- Stalkwise injectivity only uses faithful flatness on the source. -/
theorem injective_at (p : Y.ratPt) (hi : Injective (hu.baseChange v j p)) :
    Injective (j p.val.support) := by
  intro a b hab
  have inj := comparison_injective (faithfullyFlat p) (hu p)
  refine inj (hi ?_)
  exact (hu.baseChange_apply v j p a).trans
    ((congrArg (v p) hab).trans (hu.baseChange_apply v j p b).symm)

/-- No freeness or finite presentation is required at this step. -/
theorem quotient_torsionFree_at (hv : v.IsBC) (p : Y.ratPt)
    (ht : Module.IsTorsionFree (HolOs p) ((hu.baseChange v j).range.quotient p)) :
    Module.IsTorsionFree (Y.X.𝒪 p.val.support) (j.range.quotient p.val.support) :=
  torsionFree_of_comparison (faithfullyFlat p) (quotientMap_isBC hu v j hv p) ht

end Quotient

section Spread

/-- The kernel is coherent. If its inclusion vanishes at every complex point,
it vanishes at every generalization of such a point. -/
theorem injective_of_closed (hM : M.FP) (hN : N.QC) (j : M.Hom N)
    (hi : ∀ p : Y.ratPt, Injective (j p.val.support)) (x : Y.X) : Injective (j x) := by
  let := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have hK := ModSh.FP.ker j hM hN
  obtain ⟨p, hp⟩ := exists_specializes Y cxPt x
  have hz : j.ker.subtype p.val.support = 0 := by
    refine LinearMap.ext fun z ↦ hi p ?_
    exact (show j p.val.support z.val = 0 from z.property).trans (map_zero _).symm
  have he : j.ker.subtype x = 0 :=
    (((hK.ft _).eventually_zero (j.ker.subtype.homRegAt _) hz).filter_mono hp).self_of_nhds
  refine (injective_iff_map_eq_zero _).mpr fun z h ↦ ?_
  exact DFunLike.congr_fun he (show j.ker.mod x from ⟨z, h⟩)

variable [IsIntegral Y.X]

/-- At a stalk with torsion-free cokernel every germ in the generic
saturation is already in the image, by clearing a nonzero denominator. -/
theorem surjective_toSaturation (hM : M.FT) (hN : N.FP) (j : M.Hom N) (x : Y.X)
    (ht : Module.IsTorsionFree (Y.X.𝒪 x) (j.range.quotient x)) :
    Surjective (toSaturation j x) := by
  let : IsDomain (Y.X.𝒪 x) := inferInstanceAs (IsDomain (Y.X.Os x))
  intro z
  obtain ⟨a, ha, hz⟩ := (mem_saturation_iff j hM hN x z.val).mp z.property
  have he : j.range.mkQ x z.val = 0 := by
    refine ((Module.isTorsionFree_iff_smul_eq_zero.mp ht) a (j.range.mkQ x z.val) ?_).resolve_left ha
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (j.range x)).mpr hz
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero (j.range x)).mp he
  exact ⟨w, (saturation j).subtype_injective x hw⟩

/-- The image coincides with the inverse image of its generic range.
Spread surjectivity onto that coherent subsheaf, rather than trying to
spread torsion-freeness of an arbitrary stalk directly. -/
theorem range_eq_saturation_of_closed (hM : M.FT) (hN : N.FP) (j : M.Hom N)
    (ht : ∀ p : Y.ratPt, Module.IsTorsionFree (Y.X.𝒪 p.val.support)
      (j.range.quotient p.val.support)) : j.range = saturation j := by
  let := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have hS : (saturation j).mod.FP := fromGeneric_fp hN (LinearMap.range (j (genericPoint Y.X)))
  refine ModSh.Sub.ext (funext fun x ↦ Submodule.ext fun z ↦ ?_)
  constructor
  · rintro ⟨v, rfl⟩
    exact (toSaturation j x v).property
  · intro hz
    obtain ⟨p, hp⟩ := exists_specializes Y cxPt x
    have sur := surjective_toSaturation hM hN j p.val.support (ht p)
    have hx : Surjective (toSaturation j x) :=
      (((hS.ft _).eventually_surjective ((toSaturation j).homRegAt _) sur).filter_mono hp).self_of_nhds
    obtain ⟨v, hv⟩ := hx ⟨z, hz⟩
    exact ⟨v, congrArg ((saturation j).subtype x) hv⟩

end Spread

section Reflection
variable [Smooth Y.π] {v : ModSh.Map (Y.π.anHolMap cxPt) N G}

/-- No projectivity, integrality or local freeness is needed to reflect
injectivity of all stalks. Even the comparison on the target can be arbitrary. -/
theorem reflect_injective (hM : M.FP) (hN : N.QC) (hu : u.IsBC)
    (v : ModSh.Map (Y.π.anHolMap cxPt) N G) (j : M.Hom N)
    (hi : ∀ p : Y.ratPt, Injective (hu.baseChange v j p)) :
    ∀ x : Y.X, Injective (j x) :=
  injective_of_closed hM hN j fun p ↦ injective_at hu v j p (hi p)

variable [IsIntegral Y.X]

/-- Reflection of saturation does not require injectivity of the arrow.
The quotient here is the actual quotient by its image, at *all* points. -/
theorem reflect_saturation (hM : M.FT) (hN : N.FP) (hu : u.IsBC) (hv : v.IsBC)
    (j : M.Hom N) (ht : ∀ p : Y.ratPt,
      Module.IsTorsionFree (HolOs p) ((hu.baseChange v j).range.quotient p)) :
    j.range = saturation j ∧
      ∀ x : Y.X, Module.IsTorsionFree (Y.X.𝒪 x) (j.range.quotient x) := by
  have hs := range_eq_saturation_of_closed hM hN j fun p ↦
    quotient_torsionFree_at hu v j hv p (ht p)
  refine ⟨hs, fun x ↦ ?_⟩
  rw [hs]
  exact saturation_quotient_torsionFree j x

/-- Reflection on the given algebraic arrow between finitely presented
modules. For vector bundles the first two inputs are `hM.fp` and `hN.fp`. -/
theorem reflect (hM : M.FP) (hN : N.FP) (hu : u.IsBC) (hv : v.IsBC) (j : M.Hom N)
    (hi : ∀ p : Y.ratPt, Injective (hu.baseChange v j p))
    (ht : ∀ p : Y.ratPt, Module.IsTorsionFree (HolOs p) ((hu.baseChange v j).range.quotient p)) :
    (∀ x : Y.X, Injective (j x)) ∧ j.range = saturation j ∧
      ∀ x : Y.X, Module.IsTorsionFree (Y.X.𝒪 x) (j.range.quotient x) :=
  ⟨reflect_injective hM hN.qc hu v j hi, reflect_saturation hM.ft hN hu hv j ht⟩

variable [IsProjective Y.π]

/-- Projectivity is used only to recover the arrow from its analytic model.
Full faithfulness fixes the arrow itself, not just its image or its rank. -/
theorem algebraize (hM : M.FP) (hN : N.VB) (hu : u.IsBC) (hv : v.IsBC) (a : F.Hom G)
    (ha : a.ker = ⊥) (ht : ∀ p : Y.ratPt, Module.IsTorsionFree (HolOs p) (a.range.quotient p)) :
    ∃! j : M.Hom N, hu.baseChange v j = a ∧ (∀ x : Y.X, Injective (j x)) ∧
      j.range = saturation j ∧ ∀ x : Y.X, Module.IsTorsionFree (Y.X.𝒪 x) (j.range.quotient x) := by
  have hb := AlgebraicBlocks.VBAlgebraize.hom_bijective hM hu hN v hv
  obtain ⟨j, hj⟩ := hb.2 a
  refine ⟨j, ⟨hj, reflect hM hN.fp hu hv j ?_ ?_⟩, fun k hk ↦ hb.1 (hk.1.trans hj.symm)⟩
  · rw [hj]
    exact a.ker_eq_bot.mp ha
  · rwa [hj]

/-- The marked line case, using the canonical analytification of the given
line and an arbitrary genuine comparison for the ambient bundle. Nonvanishing
follows at the generic point and needs no chosen complex point. -/
theorem algebraize_line (L : Y.X.Line) (hN : N.VB) (hv : v.IsBC)
    (a : (Y.holLine cxPt L).toMod.Hom G) (ha : a.ker = ⊥)
    (ht : ∀ p : Y.ratPt, Module.IsTorsionFree (HolOs p) (a.range.quotient p)) :
    ∃! j : L.toMod.Hom N, j ≠ 0 ∧ ((Y.π.anHolMap cxPt).isBC_mapLine L).baseChange v j = a ∧
      (∀ x : Y.X, Injective (j x)) ∧ j.range = saturation j ∧
      ∀ x : Y.X, Module.IsTorsionFree (Y.X.𝒪 x) (j.range.quotient x) := by
  obtain ⟨j, hj, hj'⟩ := algebraize L.vb.fp hN ((Y.π.anHolMap cxPt).isBC_mapLine L) hv a ha ht
  refine ⟨j, ⟨?_, hj⟩, fun k hk ↦ hj' k hk.2⟩
  intro e
  let x := genericPoint Y.X
  have hi := hj.2.1 x
  rw [e] at hi
  exact (one_ne_zero : (1 : Y.X.Os x) ≠ 0) (hi (a₁ := (1 : Y.X.Os x)) (a₂ := 0) rfl)

end Reflection
end Positive.Active.Deng.ReflectSaturation
end

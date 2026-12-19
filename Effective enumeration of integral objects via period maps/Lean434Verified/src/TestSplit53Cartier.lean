import TestSplit53Lift

/-! # Detecting equivariance of a projective modification by a single ideal

Over an affine reduced base, represent the given reduced modification itself,
not just a refinement, as a blowup.  The ideal need not be the unit ideal on
the original open: being Cartier there suffices.  For an action, the missing
lift is equivalent to the Cartier condition on one arrow space. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
variable {Z M S W : Scheme.{0}} {O : Z.Opens}

/-- Every reduced projective modification of an affine reduced locally
    noetherian scheme is a blowup, even with several irreducible components. -/
theorem modification_blowup [IsAffine Z] [IsLocallyNoetherian Z]
    [AlgebraicGeometry.IsReduced Z] [AlgebraicGeometry.IsReduced M]
    (p : M ⟶ Z) [IsProjective p] [IsIso (p ∣_ O)] (hd : Dense (O : Set Z))
    (dp : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M)) :
    ∃ I : Z.IdealSheafData, Dense ((I.support.compl : Z.Opens) : Set Z) ∧
      (I.comap O.ι).IsCartier ∧ I.IsBlowup p := by
  have := IsProjective.isProper p
  obtain ⟨σ,_,j,hj⟩ := IsProjective.embedding (f := p)
  let u := sectionOver p O
  have hu : u ≫ p = O.ι := (sectionOver_cartesian p O).w.trans (Category.id_comp _)
  have : IsDominant u := ⟨by rw [DenseRange,range_section (O := O) p]; exact dp⟩
  obtain ⟨V,h,hv,s,hs,I,hI,hcoords⟩ := Hartogs49Reduced.exists_coords O hd (u ≫ j)
  obtain ⟨dI,cO,g,hg⟩ := graph_ideal p j u hu h hv s hs I hI hcoords
  let w := Z.homOfLE h ≫ u
  have hw : w.ker = ⊥ := by
    have hk := Incidence49.ker_homOfLE_of_dense h (by rwa [DenseRange,V.range_ι] at hv)
    have := IsSchemeTheoreticallyDominant.of_isDominant u
    rw [show w = Z.homOfLE h ≫ u from rfl,Scheme.Hom.ker_comp,hk,map_bot]
    exact IsSchemeTheoreticallyDominant.ker_eq_bot u
  have hr : ∀ k, (1 : Z.Line).Reg (s k) := fun k x ↦ (hs k x).line
  have hc : (I.comap p).IsCartier := by
    refine (Incidence49.incidence_cartier_of_ker w hw j (fun k ↦ (hr k).pull p)
      (stalk_comap_span hI p) ?_).2
    simp only [w,← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,Category.assoc,hu,Z.homOfLE_ι]
    exact hcoords
  let l := I.isBlowup_π.lift p hc
  have hl : l ≫ I.π = p := I.isBlowup_π.lift_fac ..
  have el : (l ≫ g) ≫ p = p := by rw [Category.assoc,hg,hl]
  have lg : l ≫ g = 𝟙 M := by
    apply ext_of_isDominant_of_isSeparated p (el.trans (Category.id_comp _).symm) u
    rw [Category.comp_id]
    exact section_comp (O := O) el
  refine ⟨I,dI,cO,hc,?_⟩
  intro Y f hf
  obtain ⟨v,hv⟩ := (I.isBlowup_π.universal f hf).exists
  refine ⟨v ≫ g,by change (v ≫ g) ≫ p = f; rw [Category.assoc,hg,hv],?_⟩
  intro t ht
  have e : t ≫ l = v := I.isBlowup_π.unique hf (by rw [Category.assoc,hl,ht]) hv
  rw [← e,Category.assoc,lg,Category.comp_id]

variable {D : Atlas S} [GroupoidLaws D] {a : Z ⟶ D.U} {z : Z ⟶ W}
open AtlasAction

/-- The ideal is not assumed invariant, not even up to a Cartier factor. -/
theorem action_iff_cartier [AlgebraicGeometry.IsReduced M] {p : M ⟶ Z} [IsSeparated p]
    [IsIso (p ∣_ O)] (A : AtlasAction D a z) (sat : A.Saturated O)
    (dp : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M)) {I : Z.IdealSheafData} (b : I.IsBlowup p) :
    (∃! B : AtlasAction D (p ≫ a) (p ≫ z), B.Equivariant A p) ↔
      (I.comap (actionPullbackMap D.t a p rfl ≫ A.act)).IsCartier := by
  constructor
  · rintro ⟨B,e,_⟩
    have := B.source_etale
    rw [e.operator rfl,comap_comp]
    exact b.isCartier.comap _
  intro h
  exact (action_iff_lift A sat dp).mpr (b.universal _ h).exists

end Positive.Whole.Split53
end

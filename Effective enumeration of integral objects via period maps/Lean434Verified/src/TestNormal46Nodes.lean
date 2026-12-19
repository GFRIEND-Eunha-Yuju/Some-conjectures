import TestNormal46Seven

/-! # Which arithmetic nodes can still require a surface modification?

Work on the generic fibre over K, not its possibly disconnected complexification.
A failed node must contain an entire surface component. If the generic fibre
is integral, the certificate condition therefore reduces to one certificate,
with no restriction to an open and with no assumption on the exceptional loops. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith
open Q478.External Positive Positive.Active Positive.PathGeneration
open Positive.Whole Positive.Whole.ConnectedCurve Positive.Whole.Seven44
open NumberField ZeroJoin
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46

section Dimension
variable {X Z : Scheme.{0}}

/-- A surface closed in a scheme of dimension at most two contains a whole
surface component, even when there are also lower-dimensional components. -/
theorem surface_component (i : Z ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim X ≤ 2) (hz : topologicalKrullDim Z = 2) :
    ∃ C ∈ irreducibleComponents X, topologicalKrullDim ↥C = 2 ∧ C ⊆ range i := by
  have h : 1 < topologicalKrullDim Z := by rw [hz]; norm_num
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height, lt_iSup_iff] at h
  obtain ⟨x,hx⟩ := h
  have hx' : 1 < Order.height (i x) := by
    rw [i.height_of_isClosedImmersion]
    exact WithBot.coe_lt_coe.mp (by simpa using hx)
  have hx2 : 2 ≤ Order.height (i x) := by
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr hx'
  obtain ⟨C,hC,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {i x} isIrreducible_singleton
  obtain ⟨y,hy⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  have eq : i x = y := by
    have sp := hy.specializes (hsub (mem_singleton _))
    by_contra ne
    have lt : i x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr sp)
      (fun h ↦ ne ((Scheme.le_iff_specializes.mp h).antisymm sp).eq)
    have le : Order.height y ≤ 2 := WithBot.coe_le_coe.mp
      ((Scheme.height_le_dim y).trans (by simpa using hd))
    have := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      ((Order.height_add_one_le lt).trans le : Order.height (i x) + 1 ≤ 1 + 1)
    exact hx'.not_ge this
  subst y
  refine ⟨C,hC,?_,?_⟩
  · obtain ⟨Y,j,hj,hr⟩ := exists_closedImmersion_range C (isClosed_of_mem_irreducibleComponents C hC)
    obtain ⟨w,hw⟩ := hr.symm.subset (hsub (mem_singleton _))
    rw [← hr, ← IsHomeomorph.topologicalKrullDim_eq _ j.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph]
    refine le_antisymm (j.dim_le_of_locallyQuasiFinite.trans hd) (le_trans ?_ (Scheme.height_le_dim w))
    rw [← j.height_of_isClosedImmersion,hw]
    simpa using (WithBot.coe_le_coe.mpr hx2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ↑(Order.height (i x)))
  · rw [← isGenericPoint_def.mp hy]
    exact closure_minimal (singleton_subset_iff.mpr (mem_range_self _)) i.isClosedEmbedding.isClosed_range

theorem surface_isIso [AlgebraicGeometry.IsIntegral X] (i : Z ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim X ≤ 2) (hz : topologicalKrullDim Z = 2) : IsIso i := by
  obtain ⟨C,hC,_,h⟩ := surface_component i hd hz
  rw [irreducibleComponents_eq_singleton, mem_singleton_iff] at hC
  subst C
  have : Surjective i := ⟨fun x ↦ h (mem_univ x)⟩
  exact isIso_of_isClosedImmersion_of_surjective i
end Dimension

section Generic
variable {S Z : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

/-- The full generic chart is saturated on all test schemes. -/
theorem generic_saturated (D : Atlas S) (b : Sp K ⟶ S) :
    NodeSaturated D (pullback.snd b D.p) (pullback.fst b D.p) := by
  intro P r t
  have ends (g : P ⟶ D.U) :
      (∃ x : P ⟶ pullback b D.p, x ≫ pullback.snd b D.p = g ∧ x ≫ pullback.fst b D.p = t) ↔
      t ≫ b = g ≫ D.p := by
    constructor
    · rintro ⟨x,rfl,h⟩
      rw [← h,Category.assoc,pullback.condition,Category.assoc]
    · exact fun e ↦ ⟨pullback.lift t g e,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _⟩
  rw [ends,ends,Category.assoc,Category.assoc,D.over]

/-- Use exactly the old finite extension, action and cover. Only the
projection from the cartesian model to the node is reparametrized. -/
theorem of_generic_certificate (e : z ≫ b = α ≫ D.p) [IsIso (pullback.lift z α e)]
    (hc : HasAtlasCertificate D (pullback.snd b D.p) (pullback.fst b D.p)) :
    HasAtlasCertificate D α z := by
  let j := pullback.lift z α e
  obtain ⟨F,hF,h,Y,u,π,sq,A,hA⟩ := hc
  have hz : j ≫ pullback.fst b D.p = z := pullback.lift_fst _ _ _
  have ha : j ≫ pullback.snd b D.p = α := pullback.lift_snd _ _ _
  refine ⟨F,hF,h,Y,u ≫ inv j,π,?_,?_⟩
  · exact sq.of_iso' (Iso.refl _) (asIso j) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using hz) (by simp)
  · rw [Category.assoc,← ha,IsIso.inv_hom_id_assoc]
    exact ⟨A,hA⟩
end Generic

section Nodes
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] [QuasiCompact D.t] [QuasiSeparated D.t]
  {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

/-- No normality of the arithmetic node or its base change is needed. -/
theorem normalized_or_surface (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J)
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z) :
    HasNormalizedCertificate D α z ∨
      (topologicalKrullDim Z = 2 ∧ PersistentCurve J ∧
        ∃ C ∈ irreducibleComponents (pullback b D.p : Scheme.{0}),
          topologicalKrullDim ↥C = 2 ∧ C ⊆ range (pullback.lift z α e)) := by
  have bd := generic_surface_bound b D.p ρ
    (P.base.isoPullback.inv.dim_le_of_locallyQuasiFinite.trans hd)
  cases hp with
  | resolved hr hi hf ha hl =>
    rcases normalized_or_exceptional ρ P (isolated J hn hd).2 hr hi hf ha hl e pos
      (node_dim_le_two bd e) hs with ok | ⟨hz,Q,bad⟩
    · exact Or.inl ok
    obtain ⟨x,hx,no⟩ := bad.centre
    have h := (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite
    have eq := dim_of_singular (I := J.reduced) hn (h.trans hd) hx
    exact Or.inr ⟨hz,⟨le_antisymm hd (eq.ge.trans h),eq,(isolated J hn hd).1,x,hx,
      curve_of_no_flag hn hd hr hi hl no⟩,surface_component _ bd hz⟩

/-- In particular on an irreducible generic fibre every proper node is done. -/
theorem normalized_of_proper [IrreducibleSpace (pullback b D.p : Scheme.{0})]
    (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J)
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D α z)
    (proper : range (pullback.lift z α e) ≠ univ) : HasNormalizedCertificate D α z := by
  apply (normalized_or_surface ρ P hn hd hp e pos hs).resolve_right
  rintro ⟨_,_,C,hC,_,h⟩
  rw [irreducibleComponents_eq_singleton, mem_singleton_iff] at hC
  exact proper (eq_univ_of_univ_subset (hC ▸ h))

/-- Exact reduction of Definition 3.1 to a single node, over K. The final
certificate can use *any* admissible modification, not just normalization. -/
theorem condition_iff_generic [AlgebraicGeometry.IsIntegral (pullback b D.p : Scheme.{0})]
    (ρ : K →+* ℂ) (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2) (hp : SevenPeriod J) :
    CertificateCondition D b ↔
      (topologicalKrullDim (pullback b D.p : Scheme.{0}) = 2 →
        HasAtlasCertificate D (pullback.snd b D.p) (pullback.fst b D.p)) := by
  constructor
  · intro hc he
    have : IsClosedImmersion (pullback.lift (pullback.fst b D.p) (pullback.snd b D.p)
        pullback.condition) := by rw [pullback.lift_fst_snd]; infer_instance
    exact hc _ _ _ pullback.condition (by rw [he]; norm_num) (generic_saturated D b)
  intro hc Y π a e _ _ pos hs
  rcases normalized_or_surface ρ P hn hd hp e pos hs with ok | ⟨hz,_⟩
  · exact ok.forget
  have bd := generic_surface_bound b D.p ρ
    (P.base.isoPullback.inv.dim_le_of_locallyQuasiFinite.trans hd)
  have := surface_isIso (pullback.lift π a e) bd hz
  exact of_generic_certificate e (hc (le_antisymm bd
    (hz.ge.trans (pullback.lift π a e).dim_le_of_locallyQuasiFinite)))
end Nodes

#print axioms normalized_or_surface
#print axioms normalized_of_proper
#print axioms condition_iff_generic
#print axioms surface_component
#print axioms surface_isIso
#print axioms generic_saturated
#print axioms of_generic_certificate
end Positive.TheoremSix.Isolated.Normal46
end

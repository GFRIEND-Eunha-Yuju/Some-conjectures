import TestSplit53

/-! # The single lifting problem for an equivariant modification

For a separated reduced modification over a saturated open, one morphism
on the base change along the target of the action suffices. No lift over the
source, isomorphism, unit or cocycle is requested. These are universal
scheme diagrams: the resulting action works on nonreduced tests as well. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated Strict46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction
variable {S Z M P W : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {z : Z ⟶ W}
  {p : M ⟶ Z} {O : Z.Opens} [IsSeparated p] [IsIso (p ∣_ O)]

private theorem ext_dense [AlgebraicGeometry.IsReduced P] {f g : P ⟶ M} (e : f ≫ p = g ≫ p)
    (d : Dense (((g ≫ p) ⁻¹ᵁ O : P.Opens) : Set P)) : f = g := by
  let U := (g ≫ p) ⁻¹ᵁ O
  have : IsDominant U.ι := ⟨by rw [DenseRange,U.range_ι]; exact d⟩
  apply ext_of_isDominant_of_isSeparated p e U.ι
  apply unique_over_open (sectionOver_cartesian p O) (i := (g ≫ p) ∣_ O)
  · rw [Category.assoc,e]; exact (isPullback_morphismRestrict (g ≫ p) O).w.symm
  · rw [Category.assoc]; exact (isPullback_morphismRestrict (g ≫ p) O).w.symm

local notation "F" => pullback.fst D.t (p ≫ a)
local notation "T" => pullback.snd D.t (p ≫ a)

/-- On any reduced separated modification the existence of just one lift of
    the action is necessary and sufficient for a unique strict action. -/
theorem action_iff_lift [AlgebraicGeometry.IsReduced M] (A : AtlasAction D a z)
    (sat : A.Saturated O) (d : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M)) :
    (∃! B : AtlasAction D (p ≫ a) (p ≫ z), B.Equivariant A p) ↔
    ∃ m : pullback D.t (p ≫ a) ⟶ M, m ≫ p = actionPullbackMap D.t a p rfl ≫ A.act := by
  constructor
  · rintro ⟨B,eqv,_⟩; exact ⟨B.act,(eqv.operator rfl).symm⟩
  rintro ⟨m,fac⟩
  have hs := A.coverSource p m fac
  have lift {Q : Scheme.{0}} (x : Q ⟶ pullback D.t (p ≫ a)) :
      Carries A.act (x ≫ F) ((x ≫ T) ≫ p) ((x ≫ m) ≫ p) := by
    have h := A.on_arrows (x ≫ actionPullbackMap D.t a p rfl)
    rw [Category.assoc,actionPullbackMap_fst,Category.assoc,actionPullbackMap_snd,
      ← Category.assoc x,Category.assoc _ _ A.act,← fac,← Category.assoc x m] at h
    exact h
  have hu : NormAction.unit D (p ≫ a) ≫ m = 𝟙 M := by
    have l := lift (NormAction.unit D (p ≫ a))
    rw [NormAction.unit,pullback.lift_fst,pullback.lift_snd,Category.id_comp] at l
    have unit := A.unit p
    rw [← Category.assoc p] at unit
    apply ext_dense (p := p) (O := O)
    · rw [Category.id_comp]; exact A.unique l unit
    · rw [Category.id_comp]; exact d
  have hm : NormAction.multiply D (p ≫ a) m hs ≫ m = pullback.fst (T) m ≫ m := by
    let u := pullback.fst (T) m
    let v := pullback.snd (T) m
    have k := lift v
    rw [show v ≫ m = u ≫ (T) from pullback.condition.symm] at k
    have ee : (u ≫ F) ≫ D.t = (v ≫ F) ≫ D.s := by
      rw [Category.assoc,pullback.condition,← Category.assoc,
        show u ≫ (T) = v ≫ m from pullback.condition,Category.assoc,hs,Category.assoc]
    have l := lift (NormAction.multiply D (p ≫ a) m hs)
    rw [NormAction.multiply,pullback.lift_fst,pullback.lift_snd] at l
    have := Smooth.isReduced (v ≫ T)
    apply ext_dense (O := O) (A.unique l (A.cocycle ee k (lift u)))
    rw [sat.preimage_eq (lift u),sat.preimage_eq k,Scheme.Hom.comp_preimage]
    exact d.preimage (v ≫ T).isOpenMap
  refine ⟨A.cover p m fac hu hm,A.cover_equivariant p m fac hu hm,?_⟩
  intro G g
  have := Smooth.isReduced (T)
  have eq : G.act = m := by
    apply ext_dense (O := O) ((g.operator rfl).symm.trans fac.symm)
    have c := lift (𝟙 _)
    simp only [Category.id_comp] at c
    rw [sat.preimage_eq c,Scheme.Hom.comp_preimage]
    exact d.preimage (T).isOpenMap
  cases G
  cases eq
  rfl

/-- In particular, the comparison from the target pullback to the source
    pullback is automatically invertible. This is not required of the lift. -/
theorem lift_cartesian [GroupoidLaws D] [AlgebraicGeometry.IsReduced M] (A : AtlasAction D a z)
    (sat : A.Saturated O) (d : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M))
    {m : pullback D.t (p ≫ a) ⟶ M} (fac : m ≫ p = actionPullbackMap D.t a p rfl ≫ A.act) :
    IsPullback (actionPullbackMap D.t a p rfl) m A.act p := by
  obtain ⟨B,g,_⟩ := (action_iff_lift A sat d).mpr ⟨m,fac⟩
  have := Smooth.isReduced (T)
  have eq : m = B.act := by
    apply ext_dense (O := O) (fac.trans (g.operator rfl))
    rw [sat.preimage_eq (g B.universal_carries),Scheme.Hom.comp_preimage]
    exact d.preimage (T).isOpenMap
  rw [eq]
  refine IsPullback.of_right ?_ (g.operator rfl) A.source_cartesian
  rw [actionPullbackMap_fst]
  exact B.source_cartesian

section Arithmetic
variable {K : IntermediateField ℚ ℂ} [GroupoidLaws D]
  {π : Z ⟶ Sp K} [LocallyOfFiniteType π]

/-- Exact dimension-free criterion for the stronger, single smooth equivariant
    arithmetic model. No data for a second resolution or for an action on the
    chosen ordinary modification occur on the right. -/
theorem smooth_stage_iff (A : AtlasAction D a π) :
    (∃ L : ArithmeticStage A, Smooth (L.p ≫ π) ∧ nnNormal L.X) ↔
    ∃ (Y : Scheme.{0}) (q : Y ⟶ Z), IsProjective q ∧ Smooth (q ≫ π) ∧
      IsIso (q ∣_ π.smoothLocus) ∧ Dense ((q ⁻¹ᵁ π.smoothLocus : Y.Opens) : Set Y) ∧
      ∃ m : pullback D.t (q ≫ a) ⟶ Y, m ≫ q = actionPullbackMap D.t a q rfl ≫ A.act := by
  constructor
  · rintro ⟨L,h,_⟩
    exact ⟨_,L.p,L.proj,h,L.iso,L.dense,L.B.act,(Equivariant.operator L.eqv rfl).symm⟩
  rintro ⟨Y,q,proj,sm,iso,d,hl⟩
  have := Smooth.isReduced (q ≫ π)
  have := IsProjective.isProper q
  obtain ⟨B,eqv,_⟩ := (action_iff_lift A A.smooth_saturated d).mpr hl
  exact ⟨⟨_,q,B,eqv,d⟩,sm,fun x ↦ ⟨((q ≫ π).smoothAt x).isDomain,normal_of_smooth (q ≫ π) x⟩⟩
end Arithmetic

section Opens
variable {k : Type} [Field k] (π : Z ⟶ Sp k) [LocallyOfFiniteType π]
  (q : M ⟶ Z) [Smooth (q ≫ π)]

/-- A smooth model can only be unchanged over intrinsically smooth points.
    The open is not assumed to come from the node itself. -/
theorem smooth_of_unchanged (U : Z.Opens) (h : IsIso (q ∣_ U)) : U ≤ π.smoothLocus := by
  have hs : Smooth (U.ι ≫ π) := by
    have e : sectionOver q U ≫ q = U.ι := (sectionOver_cartesian q U).w.trans (Category.id_comp _)
    have : IsOpenImmersion (sectionOver q U) := MorphismProperty.of_isPullback
      (P := @IsOpenImmersion) (sectionOver_cartesian q U).flip inferInstance
    rw [← e,Category.assoc]; infer_instance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq] at hs
  intro x hx
  show (⟨x,hx⟩ : U) ∈ U.ι ⁻¹ᵁ π.smoothLocus
  rw [hs]; trivial

/-- For an ambient open `V` the intrinsic intersection is automatic; leaving
    its full preimage unchanged is equivalent to smoothness there. -/
theorem ambient_open_iff [IsIso (q ∣_ π.smoothLocus)] {X : Scheme.{0}} (i : Z ⟶ X) (V : X.Opens) :
    IsIso (q ∣_ (π.smoothLocus ⊓ i ⁻¹ᵁ V)) ∧
      (IsIso (q ∣_ (i ⁻¹ᵁ V)) ↔ i ⁻¹ᵁ V ≤ π.smoothLocus) := by
  have he := isIso_restrict_iff.mp (inferInstance : IsIso (q ∣_ π.smoothLocus))
  exact ⟨isIso_restrict_iff.mpr (inf_le_left.trans he),smooth_of_unchanged π q _,
    fun h ↦ isIso_restrict_iff.mpr (h.trans he)⟩
end Opens
end Positive.Whole.Split53
end

import TestStrict46Double
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.PathGeneration Positive.Resolved
open Q478.Res Q478.Res.Glue
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open Frame44
open Part.Arrows
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)
open Whole

abbrev projection (A : Part I J f hp) : model A.N.π ⟶ I.obj := ⟨A.q,A.resolves.over⟩

abbrev chartSource (A : Part I J f hp) : chartObj A ⟶ I.obj :=
  ⟨pullback.fst B.t A.q ≫ B.s,by
    change _ ≫ I.obj.π = pullback.snd B.t A.q ≫ A.N.π
    rw [Category.assoc,show B.s ≫ I.obj.π = B.t ≫ I.obj.π from I.compat,
      ← Category.assoc, pullback.condition,Category.assoc,A.resolves.over]⟩

theorem in_fibre (x : (chartObj A).ratPt) :
    endpoints E x ⊆ (projection A).pt ⁻¹' {(chartSource A).pt x} := by
  have eq : source E ≫ projection A = toChart E ≫ chartSource A := by
    apply SFT.Hom.ext
    change E.u ≫ A.q = comparison E ≫ pullback.fst B.t A.q ≫ B.s
    rw [pullback.lift_fst_assoc,E.left]
  rintro _ ⟨z,hz,rfl⟩
  change (projection A).pt ((source E).pt z) = _
  rw [← SFT.pt_comp,eq,SFT.pt_comp,show (toChart E).pt z = x from hz]

/-- The possible multivalued locus is entirely exceptional. -/
theorem regular_finite (x : (chartObj A).ratPt)
    (h : (chartSource A).pt x ∈ locus A.U.ι I.obj.π s₀) : (endpoints E x).Finite := by
  have : IsSFT I.obj.π := I.objFT
  have inj := (analytic_resolution A.resolves s₀ A.dense).2.2.2.2.1
  apply Set.Subsingleton.finite
  intro y hy z hz
  have p : (projection A).pt y = (chartSource A).pt x := in_fibre E x hy
  have q : (projection A).pt z = (chartSource A).pt x := in_fibre E x hz
  exact inj (show (projection A).pt y ∈ _ by rw [p]; exact h)
    (show (projection A).pt z ∈ _ by rw [q]; exact h) (p.trans q.symm)

/-- These are images of *connected proper* fibres, not just arbitrary
subsets of exceptional fibres. In particular a finite image is a point. -/
theorem endpoint_topology (x : (chartObj A).ratPt) :
    IsCompact (endpoints E x) ∧ _root_.IsConnected (endpoints E x) := by
  let b := (pullbackSymmetry B.t A.q).hom
  have w : b ≫ pullback.fst A.q B.t ≫ A.N.π = (chartObj A).π := by
    rw [← Category.assoc, pullbackSymmetry_hom_comp_fst]
  let x' : BaseChange A B.t := b.an w x
  have k : comparison E ≫ b = pullback.lift E.v E.d E.right := by
    apply pullback.hom_ext <;> simp [comparison,b]
  have j : (toChart E).pt ⁻¹' {x} = E.toChange E.right E.wv ⁻¹' {x'} := by
    ext z
    change (toChart E).pt z = x ↔ E.toChange E.right E.wv z = x'
    have eq : E.toChange E.right E.wv z = b.an w ((toChart E).pt z) := by
      apply Subtype.ext
      change (pullback.lift E.v E.d E.right).pt z.val = b.pt ((comparison E).pt z.val)
      rw [← Scheme.pt.pt_comp,k]
    rw [eq]
    constructor
    · exact congrArg (b.an w)
    · intro h
      apply Subtype.ext
      apply Scheme.pt.ext
      exact (cancel_mono b).mp (congrArg (fun u : BaseChange A B.t ↦ u.val.hom) h)
  rw [endpoints,j]
  have c : Continuous ((source E).pt : (model E.T.π).ratPt → (model A.N.π).ratPt) := E.u.continuous_an E.wu
  exact ⟨((E.change_proper E.right E.wv I.compat.symm).isCompact_preimage isCompact_singleton).image c,
    (E.change_connected E.right E.wv I.compat.symm x').image _ c.continuousOn⟩

theorem small_of_lift (a : pullback B.t A.q ⟶ A.N.Y)
    (sa : a ≫ A.q = pullback.fst B.t A.q ≫ B.s) (x : (chartObj A).ratPt) :
    (endpoints E x).Finite := by
  have oa : a ≫ A.N.π = (chartObj A).π := by
    rw [← A.resolves.over,← Category.assoc a,sa]; exact (chartSource A).over
  let l : chartObj A ⟶ model A.N.π := ⟨a,oa⟩
  have eq : toChart E ≫ l = source E := SFT.Hom.ext (forced E a sa)
  apply (Set.finite_singleton (l.pt x)).subset
  rintro _ ⟨z,hz,rfl⟩
  change (source E).pt z = l.pt x
  rw [← eq,SFT.pt_comp,show (toChart E).pt z = x from hz]

/-- A geometric obstruction, not a negation of a cocycle: there is no
morphism lifting the source leg at all, even ignoring covers and laws. -/
def Obstruction : Prop :=
  (∃ x : (chartObj A).ratPt, (chartSource A).pt x ∉ locus A.U.ι I.obj.π s₀ ∧
    endpoints E x ⊆ (projection A).pt ⁻¹' {(chartSource A).pt x} ∧ endpoints E x ⊆ A.Wᶜ ∧
    IsCompact (endpoints E x) ∧ _root_.IsConnected (endpoints E x) ∧ (endpoints E x).Infinite) ∧
  ¬ ∃ a : pullback B.t A.q ⟶ A.N.Y, a ≫ A.q = pullback.fst B.t A.q ≫ B.s

theorem strict_or_obstruction (Q : PairResolution E) :
    (∃ C : AtlasAction B A.q A.N.π, comparison E ≫ C.act = E.u) ∨ Obstruction E := by
  by_cases h : ∀ x, (endpoints E x).Finite
  · obtain ⟨a,ha,oa⟩ := object_map E h
    obtain ⟨C,rfl⟩ := object_action E Q a ha oa
    exact .inl ⟨C,ha⟩
  · obtain ⟨x,hx⟩ := not_forall.mp h
    have bad := mt (regular_finite E x) hx
    obtain ⟨comp,conn⟩ := endpoint_topology E x
    refine .inr ⟨⟨x,bad,in_fibre E x,?_,comp,conn,hx⟩,?_⟩
    · intro y hy
      have p : (projection A).pt y = (chartSource A).pt x := in_fibre E x hy
      change (projection A).pt y ∉ locus A.U.ι I.obj.π s₀
      rw [p]; exact bad
    · rintro ⟨a,sa⟩; exact hx (small_of_lift E a sa x)
end Positive.TheoremSix.Isolated.Strict46

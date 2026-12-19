import TestFrozenIsolated44
import SixModificationDescent
import TestIsolatedSum45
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
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp}
    (E : A.Arrows)

/-! Transport on the actual exceptional fibres, not just on the open locus.
Sections may be empty; this does not assert trivial monodromy on a contracted
fibre. The relation below prescribes the action for *every* resolved lift. -/
section Sections
variable {Y : SchFT ℂ} (q : Y ⟶ model A.N.π)

abbrev fibreSec (x : I.obj.ratPt) :=
  {F : ↥((A.q.an A.resolves.over) ⁻¹' {x}) → Y.ratPt // Continuous F ∧ ∀ z, q.pt (F z) = z.val}

abbrev slice (r : I.arr.ratPt) := ↥(E.down ⁻¹' {r})

/-- A section on a lifted arrow fibre, with prescribed projection to one leg,
factors continuously through the corresponding object fibre. -/
theorem descend_slice (cov : IsCoveringMap (q.pt : Y.ratPt → (model A.N.π).ratPt))
    {m : B.R ⟶ B.U} [Etale m] {k : E.T.Y ⟶ A.N.Y}
    (w : k ≫ A.q = E.d ≫ m) (wk : k ≫ A.N.π = E.T.π) (wm : m ≫ I.obj.π = I.arr.π)
    (r : I.arr.ratPt) (x : I.obj.ratPt) (p : ∀ z : slice E r, A.q.an A.resolves.over (k.an wk z.val) = x)
    (onto : ∀ a, A.q.an A.resolves.over a = x → ∃ z, k.an wk z = a ∧ E.down z = r)
    (F : slice E r → Y.ratPt) (cf : Continuous F) (ef : ∀ z, q.pt (F z) = k.an wk z.val) :
    ∃ H : fibreSec q x, ∀ z : slice E r, H.val ⟨k.an wk z.val,p z⟩ = F z := by
  let g : slice E r → ↥((A.q.an A.resolves.over) ⁻¹' {x}) := fun z ↦ ⟨_,p z⟩
  have cg : Continuous g := ((k.continuous_an wk).comp continuous_subtype_val).subtype_mk _
  have sg : Function.Surjective g := by
    rintro ⟨a,ha⟩
    obtain ⟨z,hz,hr⟩ := onto a ha
    exact ⟨⟨z,hr⟩,Subtype.ext hz⟩
  have : CompactSpace (slice E r) := isCompact_iff_compactSpace.mp
    (E.down_resolution.2.2.1.isCompact_preimage isCompact_singleton)
  have := IsQuasiProjective.isSeparated A.N.π
  have hg := cg.isClosedMap.isQuotientMap cg sg
  have eq (a b : slice E r) (e : g a = g b) : F a = F b := by
    let T := E.toChange w wk ⁻¹' {E.toChange w wk a.val}
    have : ConnectedSpace ↥T := isConnected_iff_connectedSpace.mp (E.change_connected w wk wm _)
    have eh (z : T) := (E.same_change w wk wm z.val a.val).mp z.property
    let j : ↥T → slice E r := fun z ↦ ⟨z.val,(eh z).2.trans a.property⟩
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    have comp : q.pt ∘ (F ∘ j) = q.pt ∘ (fun _ : ↥T ↦ F a) := by
      funext z
      simp only [Function.comp_apply,ef]
      exact (eh z).1
    have co := cov.eq_of_comp_eq (cf.comp cj) continuous_const comp ⟨a.val,rfl⟩ rfl
    have eb : b.val ∈ T := (E.same_change w wk wm _ _).mpr
      ⟨congrArg Subtype.val e.symm,(show E.down b.val = r from b.property).trans
        (show E.down a.val = r from a.property).symm⟩
    exact (congrFun co ⟨b.val,eb⟩).symm
  let H := F ∘ Function.surjInv sg
  have he : H ∘ g = F := funext fun z ↦ eq _ _ (Function.surjInv_eq sg (g z))
  refine ⟨⟨H,hg.continuous_iff.mpr (he.symm ▸ cf),?_⟩,congrFun he⟩
  intro a
  obtain ⟨z,rfl⟩ := sg a
  exact (congrArg q.pt (congrFun he z)).trans (ef z)

variable (act : E.T.π.An s₀ → Y.ratPt → Y.ratPt)

/-- The original arrow may have many lifts. The formula must hold for all. -/
def Matches (r : I.arr.ratPt) {x y : I.obj.ratPt} (F : fibreSec q x) (G : fibreSec q y) : Prop :=
  ∀ (z : E.T.π.An s₀), E.down z = r → ∀ (hx : A.q.an A.resolves.over (E.srcUp z) = x)
    (hy : A.q.an A.resolves.over (E.tgtUp z) = y),
    act z (F.val ⟨E.srcUp z,hx⟩) = G.val ⟨E.tgtUp z,hy⟩

/-- True composition on all original pairs, as an equality of maps on
sections of the entire fibres. Not a choice of composition on resolved arrows. -/
structure FibreAction where
  move : ∀ (r : I.arr.ratPt) {x y : I.obj.ratPt}, I.source r = x → I.target r = y →
    fibreSec q x ≃ fibreSec q y
  spec : ∀ r {x y} (hs : I.source r = x) (ht : I.target r = y) F,
    Matches E q act r F (move r hs ht F)
  unit : ∀ x, move (I.identityPt x) (I.es x) (I.et x) = Equiv.refl _
  comp : ∀ z : Pairs I.source I.target,
    (move z.val.1 rfl rfl).trans (move z.val.2 z.property.symm rfl) =
      move (I.composition.mul z) (I.composition.src z) (I.composition.tgt z)

variable {q act} (laws : ArrowLaws44 (nerve E) q act) (back : InverseData (source E) (target E) q act)
  [IsFinite q.hom] [Etale q.hom]

include laws back in
theorem move_exists (r : I.arr.ratPt) {x y : I.obj.ratPt} (hs : I.source r = x) (ht : I.target r = y) :
    ∃ e : fibreSec q x ≃ fibreSec q y, ∀ F, Matches E q act r F (e F) := by
  have cov : IsCoveringMap (q.pt : Y.ratPt → (model A.N.π).ratPt) := q.finCovering_pt.covering
  have src (z : slice E r) : A.q.an A.resolves.over (E.srcUp z.val) = x :=
    (E.srcUp_eq z.val).trans ((congrArg I.source (show E.down z.val = r from z.property)).trans hs)
  have tgt (z : slice E r) : A.q.an A.resolves.over (E.tgtUp z.val) = y :=
    (E.tgtUp_eq z.val).trans ((congrArg I.target (show E.down z.val = r from z.property)).trans ht)
  let l : slice E r → ↥((A.q.an A.resolves.over) ⁻¹' {x}) := fun z ↦ ⟨_,src z⟩
  let u : slice E r → ↥((A.q.an A.resolves.over) ⁻¹' {y}) := fun z ↦ ⟨_,tgt z⟩
  have cl : Continuous l := (E.cont_srcUp.comp continuous_subtype_val).subtype_mk _
  have cu : Continuous u := (E.cont_tgtUp.comp continuous_subtype_val).subtype_mk _
  have left (a) (h : A.q.an A.resolves.over a = x) := E.lift_source a r (h.trans hs.symm)
  have right (a) (h : A.q.an A.resolves.over a = y) := E.lift_target a r (h.trans ht.symm)
  have fw (F : fibreSec q x) : ∃ G : fibreSec q y, ∀ z : slice E r,
      G.val (u z) = act z.val (F.val (l z)) := by
    have e (z : slice E r) : E.srcUp z.val = q.pt (F.val (l z)) := (F.property.2 (l z)).symm
    refine descend_slice E q cov E.right E.wv I.compat.symm r y tgt right _ ?_ ?_
    · exact laws.continuous.comp
        ((continuous_subtype_val.prodMk (F.property.1.comp cl)).subtype_mk e)
    · exact fun z ↦ laws.target _ _ (e z)
  have bw (G : fibreSec q y) : ∃ F : fibreSec q x, ∀ z : slice E r,
      F.val (l z) = back.back z.val (G.val (u z)) := by
    have e (z : slice E r) : E.tgtUp z.val = q.pt (G.val (u z)) := (G.property.2 (u z)).symm
    refine descend_slice E q cov E.left E.wu rfl r x src left _ ?_ ?_
    · exact back.continuous.comp
        ((continuous_subtype_val.prodMk (G.property.1.comp cu)).subtype_mk e)
    · exact fun z ↦ back.target _ _ (e z)
  choose f hf using fw
  choose g hg using bw
  refine ⟨⟨f,g,?_,?_⟩,fun F z hz _ _ ↦ (hf F ⟨z,hz⟩).symm⟩
  · intro F
    apply Subtype.ext
    funext a
    obtain ⟨z,hz,hr⟩ := left a.val a.property
    have he : l ⟨z,hr⟩ = a := Subtype.ext hz
    rw [← he,hg,hf]
    exact back.left _ _ (F.property.2 (l ⟨z,hr⟩)).symm
  · intro G
    apply Subtype.ext
    funext a
    obtain ⟨z,hz,hr⟩ := right a.val a.property
    have he : u ⟨z,hr⟩ = a := Subtype.ext hz
    rw [← he,hf,hg]
    exact back.right _ _ (G.property.2 (u ⟨z,hr⟩)).symm

include laws back in
/-- The second arrow can be prescribed over any original composable pair.
This supplies the cocycle pointwise at *every* point of the final fibre. -/
theorem fibre_action : Nonempty (FibreAction E q act) := by
  let M (r : I.arr.ratPt) {x y : I.obj.ratPt} (hs : I.source r = x) (ht : I.target r = y) :=
    (move_exists E laws back r hs ht).choose
  have hm (r : I.arr.ratPt) {x y : I.obj.ratPt} (hs : I.source r = x) (ht : I.target r = y) (F) :
      Matches E q act r F (M r hs ht F) := (move_exists E laws back r hs ht).choose_spec F
  refine ⟨⟨M,hm,?_,?_⟩⟩
  · intro x
    apply Equiv.ext
    intro F
    apply Subtype.ext
    funext a
    obtain ⟨z,hz,hd⟩ := E.lift_target a.val (I.identityPt x)
      ((show A.q.an A.resolves.over a.val = x from a.property).trans (I.et x).symm)
    have hu : z ∈ (nerve E).units := ⟨x,hd.symm⟩
    have hs : E.srcUp z = a.val := ((nerve E).same z hu).trans hz
    have h₁ : A.q.an A.resolves.over (E.srcUp z) = x := by rw [hs]; exact a.property
    have h₂ : A.q.an A.resolves.over (E.tgtUp z) = x := by rw [hz]; exact a.property
    have e := hm _ (I.es x) (I.et x) F z hd h₁ h₂
    rw [show (⟨E.srcUp z,h₁⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {x})) = a from Subtype.ext hs,
      show (⟨E.tgtUp z,h₂⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {x})) = a from Subtype.ext hz] at e
    exact e.symm.trans (laws.unit z hu _ (hs.trans (F.property.2 a).symm))
  · intro z
    apply Equiv.ext
    intro F
    apply Subtype.ext
    funext a
    obtain ⟨r,hr,hd⟩ := E.lift_target a.val z.val.2 a.property
    obtain ⟨w,hw,hw'⟩ := E.prescribe_second r z hd
    have d₁ : E.down (E.first w) = z.val.1 := by rw [(E.lift_eq w).1,hw']
    have d₂ : E.down (E.second w) = z.val.2 := by rw [hw,hd]
    have d₃ : E.down (E.composite w) = I.composition.mul z := by rw [(E.lift_eq w).2.2,hw']
    have l : E.srcUp (E.composite w) = E.srcUp (E.first w) := (congrFun E.start w).symm
    have m : E.srcUp (E.second w) = E.tgtUp (E.first w) := (congrFun E.middle w).symm
    have j : E.tgtUp (E.second w) = a.val := by rw [hw,hr]
    have k : E.tgtUp (E.composite w) = a.val := (congrFun E.finish w).symm.trans j
    have hx : A.q.an A.resolves.over (E.srcUp (E.first w)) = I.source z.val.1 := by rw [E.srcUp_eq,d₁]
    have hy : A.q.an A.resolves.over (E.tgtUp (E.first w)) = I.target z.val.1 := by rw [E.tgtUp_eq,d₁]
    let G := M z.val.1 rfl rfl F
    let b : ↥((A.q.an A.resolves.over) ⁻¹' {I.source z.val.1}) := ⟨_,hx⟩
    let c : ↥((A.q.an A.resolves.over) ⁻¹' {I.target z.val.1}) := ⟨_,hy⟩
    have e₁ : act (E.first w) (F.val b) = G.val c := hm _ rfl rfl F _ d₁ hx hy
    have e₂ := hm z.val.2 z.property.symm rfl G _ d₂ (by rw [m]; exact hy) (by rw [j]; exact a.property)
    have e₃ := hm _ (I.composition.src z) (I.composition.tgt z) F _ d₃ (by rw [l]; exact hx)
      (by rw [k]; exact a.property)
    rw [show (⟨E.srcUp (E.second w),_⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {I.target z.val.1})) = c
      from Subtype.ext m,show (⟨E.tgtUp (E.second w),_⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {I.target z.val.2})) = a
      from Subtype.ext j,← e₁] at e₂
    rw [show (⟨E.srcUp (E.composite w),_⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {I.source z.val.1})) = b
      from Subtype.ext l,show (⟨E.tgtUp (E.composite w),_⟩ : ↥((A.q.an A.resolves.over) ⁻¹' {I.target z.val.2})) = a
      from Subtype.ext k] at e₃
    exact e₂.symm.trans ((laws.comp w _ (F.property.2 b).symm).trans e₃)
end Sections
#print axioms fibre_action
end Positive.TheoremSix.Isolated.Frame44

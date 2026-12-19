import WholeHypothesisCut
import WholeCommonWindow

/-! # Curve projections on the complex fibre of the presented atlas

An invariant projection on a saturated open of the *ambient* atlas is enough
as soon as a node meets the generic point of its curve. The node itself need
not be a curve, irreducible, or geometrically connected. For a direct projection we use
the identity cover. For an invariant map to
an auxiliary variety admitting a finite étale cover with a curve projection,
we pull that cover back over the entire normalization, acting trivially on
the new coordinate. Only the domain of the final map is shrunk. The detected
point need not be smooth. When the complex source is finite we mark an
arrow first, so even an arbitrary open with a noninvariant map suffices.

If the projections leave curves, we bound the number of finite-image
centres on the chosen RET curve using logarithmic discrepancy for each
subset of the base boundary. The obstruction is at all places and depths
on one arithmetic node. Its exclusion is not asserted from lifts alone.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.EffectiveVojta Q478.External
open Positive Positive.Active Positive.PathGeneration
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
universe u v i
namespace Positive.Whole.ConnectedCurve

section Points
variable {X Y : Scheme.{0}}

/-- On a scheme the order is special-to-general. -/
theorem positive_pair (X : Scheme.{0}) :
    0 < topologicalKrullDim X ↔ ∃ x y : X, x < y := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_pos_iff]

theorem curve_order (X : Scheme.{0}) : topologicalKrullDim X ≤ 1 ↔
    ∀ x : X, IsMin x ∨ IsMax x := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_le_one_iff]

/-- A single image point having a strict specialization suffices. No
irreducibility or dimension restriction on the source is used. -/
theorem dominant_at [IrreducibleSpace Y] (hd : topologicalKrullDim Y ≤ 1)
    (f : X ⟶ Y) (x : X) {t : Y} (ht : t < f x) : IsDominant f := by
  have hm : IsMax (f x) := ((curve_order Y).mp hd (f x)).resolve_left
    (fun h ↦ ht.not_ge (h ht.le))
  have hg := genericPoint_specializes (f x)
  have eq : genericPoint Y = f x := (hg.antisymm
    (Scheme.le_iff_specializes.mp (hm (Scheme.le_iff_specializes.mpr hg)))).eq
  refine ⟨fun z ↦ closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self x)) ?_⟩
  rw [← eq,(genericPoint_spec Y).def]
  trivial

open TopologicalSpace in
/-- Two different values anywhere on a connected subset suffice. In particular
one need not isolate an irreducible open or even work on a connected source. -/
theorem dominant_of_connected [NoetherianSpace X] [IrreducibleSpace Y]
    (hd : topologicalKrullDim Y ≤ 1) (g : X ⟶ Y) {s : Set X} (hc : _root_.IsPreconnected s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hne : g x ≠ g y) : IsDominant g := by
  by_contra hn
  have constant {a b : X} (h : a ⤳ b) : g b = g a := by
    by_contra hne
    exact hn (dominant_at hd g a (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (h.map g.continuous)) (fun e ↦ hne ((Scheme.le_iff_specializes.mp e).antisymm (h.map g.continuous)).eq)))
  have closed (W : Set Y) : IsClosed (g ⁻¹' W) := by
    let F := {C ∈ irreducibleComponents X | (C ∩ g ⁻¹' W).Nonempty}
    have hf : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h ↦ h.1
    have he : g ⁻¹' W = ⋃ C ∈ F, C := by
      ext z
      constructor
      · intro hz
        exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,
          ⟨irreducibleComponent_mem_irreducibleComponents z, z,mem_irreducibleComponent,hz⟩,
          mem_irreducibleComponent⟩
      · intro hz
        obtain ⟨C,⟨hC,w,hw,hw'⟩,hz⟩ := Set.mem_iUnion₂.mp hz
        have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
        change g z ∈ W
        rw [constant (hg.specializes hz),← constant (hg.specializes hw)]
        exact hw'
    rw [he]
    exact hf.isClosed_biUnion fun C h ↦ isClosed_of_mem_irreducibleComponents C h.1
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hc _ _ (closed {g x}) (closed {g x}ᶜ)
    (fun z _ ↦ em (g z = g x)) ⟨x,hx,rfl⟩ ⟨y,hy,Ne.symm hne⟩
  exact hz' hz

end Points

/-- An algebraic projection on an open of the original complex groupoid.
When the source is finite, neither saturation nor invariance is needed.
Otherwise invariance is scheme-theoretic and holds on arbitrary tests. -/
structure Projection (R : Atlas (Sp ℂ)) where
  U : R.U.Opens
  Y : SchFT ℂ
  [sm : Smooth Y.π]
  [pr : IsProjective Y.π]
  [integral : AlgebraicGeometry.IsIntegral Y.X]
  dim : topologicalKrullDim Y.X = 1
  deg : 0 < degree (canonical Y.π)
  g : U.toScheme ⟶ Y.X
  «over» : g ≫ Y.π = U.ι ≫ R.p
  transport : IsFinite R.s ∨ R.s ⁻¹ᵁ U = R.t ⁻¹ᵁ U ∧
    ∀ {P : Scheme.{0}} (r : P ⟶ R.R) (x y : P ⟶ U.toScheme),
    r ≫ R.t = x ≫ U.ι → r ≫ R.s = y ≫ U.ι → y ≫ g = x ≫ g

attribute [local instance] Projection.sm Projection.pr Projection.integral

/-- Unlike `Projection`, the map is global but its target need
not itself be projective or of general type. Only the auxiliary finite
étale scheme must map to a projective curve. No lift to it is assumed. -/
structure ViaCover (R : Atlas (Sp ℂ)) where
  Y : SchFT ℂ
  g : R.U ⟶ Y.X
  «over» : g ≫ Y.π = R.p
  transport : R.s ≫ g = R.t ≫ g ∨ IsFinite R.s
  V : Scheme.{0}
  q : V ⟶ Y.X
  [fin : IsFinite q]
  [et : Etale q]
  C : SchFT ℂ
  [sm : Smooth C.π]
  [pr : IsProjective C.π]
  [integral : AlgebraicGeometry.IsIntegral C.X]
  dim : topologicalKrullDim C.X = 1
  deg : 0 < degree (canonical C.π)
  v : V ⟶ C.X
  base : v ≫ C.π = q ≫ Y.π

attribute [local instance] ViaCover.fin ViaCover.et ViaCover.sm ViaCover.pr ViaCover.integral

/-- A nonclosed image, either on the original atlas or at one point above it. -/
def Detected (R : Atlas (Sp ℂ)) (z : R.U) : Prop :=
  (∃ (F : Projection R) (x : F.U.toScheme), F.U.ι x = z ∧ ∃ t, t < F.g x) ∨
  ∃ (F : ViaCover R) (w : F.V), F.q w = F.g z ∧ ∃ t, t < F.v w

/-- No uniform choice of a projection, or finite list of projections, is needed. -/
def Separated (R : Atlas (Sp ℂ)) : Prop := ∀ ⦃x y : R.U⦄, x < y → Detected R y

section Window
variable {S X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}

/-- Make the identity cover with the exact anchor and structure morphism
required by `ComplexWindow`; effectivity of an action is not needed. -/
theorem window_of_big (A : AtlasAction D a π) (E : X.Opens)
    (hs : A.Saturated E) (hd : Dense (E : Set X)) (U : X.Opens) (hu : A.Saturated U)
    (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [AlgebraicGeometry.IsIntegral Y.X]
    (dy : 0 < topologicalKrullDim Y.X) (dk : Big (canonical Y.π))
    (f : U.toScheme ⟶ Y.X) [IsDominant f] (hi : A.Invariant U f)
    (hf : f ≫ Y.π = U.ι ≫ π) : ComplexWindow A E := by
  let q := 𝟙 X
  have sq : IsPullback q (q ≫ π) π (𝟙 _) := by
    simpa only [q,Category.id_comp] using (IsPullback.of_id_fst (f := π))
  let B := A.baseChange sq
  have hq : B.Equivariant A q := by
    intro P r x y h
    exact ((A.carries_baseChange_iff sq).mp h).1
  let L := U ⊓ E
  let j := X.homOfLE (show L ≤ U from inf_le_left)
  have hj : IsDominant j := AtlasAction.dense_shrink U E hd
  have hr : IsDominant (q ∣_ L) :=
    IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance L
  let w := (q ∣_ L) ≫ j
  have hw : w ≫ U.ι = (q ⁻¹ᵁ L).ι ≫ q := by
    unfold w j
    rw [Category.assoc,Scheme.homOfLE_ι,morphismRestrict_ι]
  have hg : IsDominant (w ≫ f) := by unfold w; infer_instance
  obtain ⟨x⟩ := (w ≫ f).denseRange.nonempty
  refine ⟨X,q,inferInstance,inferInstance,inferInstance,B,hq,q ⁻¹ᵁ L,⟨x.1,x.2⟩,
    hq.saturated_preimage (hu.inf hs),q.preimage_mono inf_le_right,Y,inferInstance,
    inferInstance,inferInstance,dy,dk,
    w ≫ f,hg,?_,?_⟩
  · intro P r x y h
    have k : Carries A.act r ((x ≫ w) ≫ U.ι) ((y ≫ w) ≫ U.ι) := by
      simpa only [Category.assoc,hw] using hq h
    simpa only [Category.assoc] using hi k
  · rw [Category.assoc,hf,← Category.assoc,hw,Category.assoc]

/-! Mark the object from which an arrow starts.  The groupoid now acts
by composition on the arrow, keeping the marked coordinate fixed. -/
section Marking
variable (A : AtlasAction D a π)
local notation "r₀" => pullback.fst D.t a
local notation "u₀" => pullback.snd D.t a
local notation "r₁" => pullback.fst D.t (A.act ≫ a)
local notation "u₁" => pullback.snd D.t (A.act ≫ a)

private def composeArrow : pullback D.t (A.act ≫ a) ⟶ pullback D.t a :=
  let e : r₁ ≫ D.t = (u₁ ≫ r₀) ≫ D.s := by
    rw [pullback.condition,A.source,Category.assoc]
  pullback.lift (D.join r₁ (u₁ ≫ r₀) e) (u₁ ≫ u₀) (by
    rw [D.join_t,Category.assoc,pullback.condition,Category.assoc])

private theorem compose_fst {P : Scheme.{0}} (r : P ⟶ D.R) (x : P ⟶ pullback D.t a)
    (e : r ≫ D.t = x ≫ A.act ≫ a) :
    (pullback.lift r x e ≫ composeArrow A) ≫ r₀ =
      D.join r (x ≫ r₀) (by rw [e,A.source,Category.assoc]) := by
  rw [Category.assoc]
  unfold composeArrow
  simp only [pullback.lift_fst,D.pre_join,pullback.lift_snd_assoc]

private theorem compose_snd : composeArrow A ≫ u₀ = u₁ ≫ u₀ := pullback.lift_snd ..

private theorem compose_act : composeArrow A ≫ A.act =
    actionPullbackMap D.t a A.act rfl ≫ A.act := by
  let m := actionPullbackMap D.t a A.act rfl
  have h : Carries A.act r₁ (u₁ ≫ A.act) (m ≫ A.act) := by
    simpa only [m,actionPullbackMap_fst,actionPullbackMap_snd] using A.on_arrows m
  have e : r₁ ≫ D.t = (u₁ ≫ r₀) ≫ D.s := by
    rw [pullback.condition,A.source,Category.assoc]
  have h' := A.on_arrows (composeArrow A)
  rw [compose_snd,show composeArrow A ≫ r₀ = D.join r₁ (u₁ ≫ r₀) e from pullback.lift_fst ..] at h'
  exact A.unique h' (A.cocycle e (A.on_arrows u₁) h)

/-- Right translation on the arrow scheme of `A`.  In particular there is
no freeness, separatedness or effectiveness condition on the action. -/
def markedAction [GroupoidLaws D] : AtlasAction D (A.act ≫ a) (A.act ≫ π) where
  act := composeArrow A
  source := by
    rw [← Category.assoc,compose_act,Category.assoc]
    exact (congrArg (actionPullbackMap D.t a A.act rfl ≫ ·) A.source).trans
      (actionPullbackMap_fst_assoc ..)
  «over» := by rw [A.over,← Category.assoc,compose_snd,Category.assoc]
  unit := by
    intro P x
    refine ⟨by simp, pullback.hom_ext ?_ ?_⟩
    · rw [compose_fst]
      refine Eq.trans ?_ (GroupoidLaws.left (D := D) (x ≫ r₀))
      apply Datum.join_congr (D := D) _ rfl
      rw [Category.assoc,← Category.assoc A.act a,A.source,Category.assoc,Category.assoc]
    · rw [Category.assoc,compose_snd,pullback.lift_snd_assoc]
  cocycle := by
    rintro P r s x y z e ⟨es,rfl⟩ ⟨er,rfl⟩
    refine ⟨(D.join_t r s e).trans es, pullback.hom_ext ?_ ?_⟩
    · rw [compose_fst,compose_fst]
      refine (GroupoidLaws.assoc (D := D) r s (x ≫ r₀) e
        (by rw [es,A.source,Category.assoc])).trans ?_
      exact Datum.join_congr (D := D) rfl (compose_fst A s x es).symm
    · simp only [Category.assoc,compose_snd,pullback.lift_snd_assoc]

theorem marked_equivariant [GroupoidLaws D] : (markedAction A).Equivariant A A.act := by
  rintro P r x y ⟨e,rfl⟩
  change Carries A.act r (x ≫ A.act) ((pullback.lift r x e ≫ composeArrow A) ≫ A.act)
  rw [Category.assoc,compose_act,← Category.assoc]
  simpa only [Category.assoc,actionPullbackMap_fst,actionPullbackMap_snd,pullback.lift_fst,
    pullback.lift_snd_assoc] using A.on_arrows (pullback.lift r x e ≫ actionPullbackMap D.t a A.act rfl)

theorem marked_fixed [GroupoidLaws D] : (markedAction A).act ≫ u₀ = u₁ ≫ u₀ := compose_snd A
end Marking

variable {b : Sp ℂ ⟶ S}
local notation "R" => RelativeDiagonal.R₀ D b

/-- Original arrows lift with the prescribed endpoints, not just up to
agreement of their images on complex points. -/
private theorem lift_arrow (A : AtlasAction D a π) (f : X ⟶ (R).U)
    (hp : f ≫ (R).p = π) (ha : f ≫ RelativeDiagonal.uMap D b = a)
    {P : Scheme.{0}} {r : P ⟶ D.R} {x y : P ⟶ X} (h : Carries A.act r x y) :
    ∃ k : P ⟶ (R).R, k ≫ (R).t = x ≫ f ∧ k ≫ (R).s = y ≫ f := by
  obtain ⟨ht,hs,he⟩ := A.ends h
  have e : r ≫ D.t = (x ≫ f) ≫ RelativeDiagonal.uMap D b := by
    rw [Category.assoc,ha,ht]
  let sq := RelativeDiagonal.target_isPullback D b
  let k := sq.lift r (x ≫ f) e
  have hk : k ≫ (R).t = x ≫ f := sq.lift_snd ..
  have kr : k ≫ RelativeDiagonal.rMap D b = r := sq.lift_fst ..
  refine ⟨k,hk,(RelativeDiagonal.obj_isPullback D b).hom_ext ?_ ?_⟩
  · rw [Category.assoc,(R).over,← Category.assoc,hk,Category.assoc,Category.assoc,hp,he]
  · rw [Category.assoc,BaseChange.s_map,← Category.assoc,kr,Category.assoc,ha,hs]

/-- Only finiteness over the indicated complex fibre is needed. -/
theorem finite_action [GroupoidLaws D] (A : AtlasAction D a π) (f : X ⟶ (R).U)
    (ha : f ≫ RelativeDiagonal.uMap D b = a) (hf : IsFinite (R).s) : IsFinite A.act := by
  let sq := RelativeDiagonal.source_isPullback D b
  let m := pullback.fst D.t a
  have e : m ≫ D.s = (A.act ≫ f) ≫ RelativeDiagonal.uMap D b := by
    rw [Category.assoc,ha,A.source]
  let k := sq.lift m (A.act ≫ f) e
  have hk : IsPullback k A.act (R).s f := by
    refine IsPullback.of_right ?_ (sq.lift_snd ..) sq
    rw [show k ≫ RelativeDiagonal.rMap D b = m from sq.lift_fst ..,ha]
    exact A.source_cartesian
  exact MorphismProperty.of_isPullback (P := @IsFinite) hk hf

/-- A dominant map on an arbitrary open in an invariant coordinate can be
used without any further shrinking assumption on the original open. -/
theorem window_of_fixed (A : AtlasAction D a π) (E : X.Opens)
    (hs : A.Saturated E) (hd : Dense (E : Set X)) {V : Scheme.{0}} (u : X ⟶ V)
    [IsDominant u] (hu : A.act ≫ u = pullback.snd D.t a ≫ u)
    (ρ : V ⟶ Sp ℂ) (eq : u ≫ ρ = π) (U : V.Opens)
    (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [AlgebraicGeometry.IsIntegral Y.X]
    (dy : 0 < topologicalKrullDim Y.X) (dk : Big (canonical Y.π))
    (v : U.toScheme ⟶ Y.X) [IsDominant v] (hv : v ≫ Y.π = U.ι ≫ ρ) : ComplexWindow A E := by
  have ht : A.Saturated (u ⁻¹ᵁ U) := by
    unfold AtlasAction.Saturated
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,hu]
  have : IsDominant (u ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance U
  apply window_of_big A E hs hd _ ht Y dy dk ((u ∣_ U) ≫ v)
  · rintro P r x y ⟨e,h⟩
    have hxy : y ≫ (u ∣_ U) = x ≫ (u ∣_ U) := by
      apply (cancel_mono U.ι).mp
      rw [Category.assoc,Category.assoc,morphismRestrict_ι,← Category.assoc,← Category.assoc,← h,
        Category.assoc,hu,pullback.lift_snd_assoc]
    rw [← Category.assoc,← Category.assoc,hxy]
  · rw [Category.assoc,hv,morphismRestrict_ι_assoc,eq]

/-- A finite action turns **any** finite étale cover with a dominant map
on an open into an equivariant window. Neither that cover nor that open nor
the map comes with descent data. The cover may miss components. -/
theorem window_of_free_cover [GroupoidLaws D] (A : AtlasAction D a π) [IsFinite A.act]
    (E : X.Opens) (hs : A.Saturated E) (hd : Dense (E : Set X))
    {V : Scheme.{0}} (j : V ⟶ X) [IsFinite j] [Etale j] (U : V.Opens)
    (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [AlgebraicGeometry.IsIntegral Y.X]
    (dy : 0 < topologicalKrullDim Y.X) (dk : Big (canonical Y.π))
    (v : U.toScheme ⟶ Y.X) [IsDominant v] (hv : v ≫ Y.π = U.ι ≫ j ≫ π) : ComplexWindow A E := by
  let u := pullback.snd D.t a
  let H : AtlasAction D (A.act ≫ a) u :=
    ⟨(markedAction A).act,(markedAction A).source,marked_fixed A,
      (markedAction A).unit,(markedAction A).cocycle⟩
  let sq := IsPullback.of_hasPullback u j
  let f := pullback.fst u j
  let k := pullback.snd u j
  let C := (H.baseChange sq).compBase (j ≫ π)
  have hC : C.Equivariant (markedAction A) f := by
    intro P r x y hc
    exact ((H.carries_baseChange_iff sq).mp hc).1
  have eq : f ≫ A.act ≫ π = k ≫ j ≫ π := by
    rw [A.over,← Category.assoc,show f ≫ u = k ≫ j from sq.w,Category.assoc]
  have su : Surjective u := by
    let i := pullback.lift (a ≫ D.unit) (𝟙 X) (by simp : (a ≫ D.unit) ≫ D.t = 𝟙 X ≫ a)
    have ei : i ≫ u = 𝟙 X := pullback.lift_snd ..
    exact ⟨fun x ↦ ⟨i x,by rw [← Scheme.Hom.comp_apply,ei]; rfl⟩⟩
  have sk : Surjective k := MorphismProperty.of_isPullback (P := @Surjective) sq su
  have := A.source_etale
  have hA : (markedAction A).Equivariant A A.act := marked_equivariant A
  apply HypothesisCut.window_of_finite_etale hA rfl (le_refl (A.act ⁻¹ᵁ E))
  apply HypothesisCut.window_of_finite_etale hC eq (le_refl (f ⁻¹ᵁ A.act ⁻¹ᵁ E))
  exact window_of_fixed C _ (hC.saturated_preimage (hA.saturated_preimage hs))
    ((hd.preimage A.act.isOpenMap).preimage f.isOpenMap) k (H.baseChange sq).over _ rfl U Y dy dk v hv

/-- Pull back `q` over the entire node. For invariant `g`, let the
action fix the extra coordinate. Otherwise mark an arrow first. -/
theorem window_via_cover [GroupoidLaws D] (A : AtlasAction D a π) (f : X ⟶ (R).U)
    (hp : f ≫ (R).p = π) (ha : f ≫ RelativeDiagonal.uMap D b = a)
    (E : X.Opens) (hs : A.Saturated E) (hd : Dense (E : Set X))
    (F : ViaCover R) (x : X) (w : F.V) (hw : F.q w = F.g (f x))
    {t : F.C.X} (ht : t < F.v w) : ComplexWindow A E := by
  let k := f ≫ F.g
  let sq := IsPullback.of_hasPullback k F.q
  let j := pullback.fst k F.q
  let u := pullback.snd k F.q
  have eq : j ≫ π = u ≫ F.q ≫ F.Y.π := by
    rw [← Category.assoc,← sq.w,Category.assoc]
    unfold k
    rw [Category.assoc,F.over,hp]
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := F.q) x w hw.symm
  let T := (⊤ : (pullback k F.q : Scheme.{0}).Opens)
  have dom : IsDominant (T.ι ≫ u ≫ F.v) :=
    dominant_at F.dim.le _ (⟨z,trivial⟩ : T.toScheme) (t := t) (by
      change t < F.v (pullback.snd k F.q z)
      rwa [hz])
  have hpos : 0 < topologicalKrullDim F.C.X := by rw [F.dim]; exact zero_lt_one
  have hb := CurvePeriod.big_of_degree F.C.π F.dim F.deg
  rcases F.transport with hi | hfin
  · have hk : A.act ≫ k = pullback.snd D.t a ≫ k := by
      obtain ⟨r,hr,hr'⟩ := lift_arrow A f hp ha A.universal_carries
      unfold k
      rw [← Category.assoc,← hr',Category.assoc,hi,← Category.assoc,hr,Category.assoc]
    let H : AtlasAction D a k := ⟨A.act,A.source,hk,A.unit,A.cocycle⟩
    let B := (H.baseChange sq).compBase (F.q ≫ F.Y.π)
    have hj : B.Equivariant A j := by
      intro P r x y hc
      exact ((H.carries_baseChange_iff sq).mp hc).1
    apply HypothesisCut.window_of_finite_etale hj eq (le_refl (j ⁻¹ᵁ E))
    apply window_of_big B _ (hj.saturated_preimage hs) (hd.preimage j.isOpenMap)
      T (by unfold AtlasAction.Saturated T; simp) F.C hpos hb (T.ι ≫ u ≫ F.v)
    · intro P r x y hc
      have e : (y ≫ T.ι) ≫ u = (x ≫ T.ι) ≫ u := ((H.carries_baseChange_iff sq).mp hc).2
      simpa only [Category.assoc] using congrArg (· ≫ F.v) e
    · simp only [Category.assoc,F.base,u]
  · have := finite_action A f ha hfin
    apply window_of_free_cover A E hs hd j T F.C hpos hb (T.ι ≫ u ≫ F.v)
    rw [Category.assoc,Category.assoc,F.base,eq]

/-- Even if the detected point is outside the allowed locus we can shrink
to that dense locus after establishing dominance on the full inverse image. -/
theorem window_of_detected [GroupoidLaws D] (A : AtlasAction D a π) (f : X ⟶ (R).U)
    (hp : f ≫ (R).p = π) (ha : f ≫ RelativeDiagonal.uMap D b = a)
    (E : X.Opens) (hs : A.Saturated E) (hd : Dense (E : Set X))
    (x : X) (h : Detected R (f x)) : ComplexWindow A E := by
  rcases h with h | ⟨F,w,hw,t,ht⟩
  case inr => exact window_via_cover A f hp ha E hs hd F x w hw ht
  obtain ⟨F,z,ez,t,ht⟩ := h
  let V := f ⁻¹ᵁ F.U
  let u := f ∣_ F.U
  have eu : u ≫ F.U.ι = V.ι ≫ f := morphismRestrict_ι f F.U
  have hx : f x ∈ F.U := by rw [← ez]; exact z.property
  let x' : V.toScheme := ⟨x,hx⟩
  have ex : u x' = z := by
    apply F.U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,eu,ez]; rfl
  have dom : IsDominant (u ≫ F.g) := dominant_at F.dim.le _ x' (t := t) (by
    rw [Scheme.Hom.comp_apply,ex]; exact ht)
  rcases F.transport with hf | ⟨sat,inv⟩
  · have := finite_action A f ha hf
    apply window_of_free_cover A E hs hd (𝟙 X) V F.Y (by rw [F.dim]; exact zero_lt_one)
      (CurvePeriod.big_of_degree F.Y.π F.dim F.deg) (u ≫ F.g)
    rw [Category.id_comp,Category.assoc,F.over,← Category.assoc,eu,Category.assoc,hp]
  have hv : A.Saturated V := by
    obtain ⟨k,hk,hl⟩ := lift_arrow A f hp ha A.universal_carries
    change A.act ⁻¹ᵁ f ⁻¹ᵁ F.U = pullback.snd D.t a ⁻¹ᵁ f ⁻¹ᵁ F.U
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,← hl,← hk,
      Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,sat]
  apply window_of_big A E hs hd V hv F.Y (by rw [F.dim]; exact zero_lt_one)
    (CurvePeriod.big_of_degree F.Y.π F.dim F.deg) (u ≫ F.g)
  · intro P r x y h
    obtain ⟨k,hk,hl⟩ := lift_arrow A f hp ha h
    simpa only [Category.assoc] using inv k (x ≫ u) (y ≫ u)
      (by rw [hk,Category.assoc,Category.assoc,eu]) (by rw [hl,Category.assoc,Category.assoc,eu])
  · rw [Category.assoc,F.over,← Category.assoc,eu,Category.assoc,hp]
end Window

section Nodes
attribute [local instance] NormalModification.qc
open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
variable {S Z : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S} {π : Z ⟶ Sp ℂ}
  {a : Z ⟶ D.U} {A : AtlasAction D a π}

/-- Intrinsic alternative on an individual complex node *before* normalizing.
The finite case requires finiteness only over this node, not on the atlas.
In particular, the auxiliary map need not extend to any ambient open. -/
def LocalTarget (A : AtlasAction D a π) : Prop :=
  (∃ (U : Z.Opens) (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsProjective Y.π)
      (_ : AlgebraicGeometry.IsIntegral Y.X) (g : U.toScheme ⟶ Y.X),
      0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧ IsDominant g ∧
      A.Saturated U ∧ A.Invariant U g ∧ g ≫ Y.π = U.ι ≫ π) ∨
  (IsFinite A.act ∧ ∃ (V : SchFT ℂ) (j : V.X ⟶ Z), IsFinite j ∧ Etale j ∧
    j ≫ π = V.π ∧ HypothesisCut.OpenTarget V)

/-- An arbitrary finite étale map to the complex node, and two values on
a connected subset of one open upstairs. No equivariance, extension of the
map, surjectivity of the cover or irreducibility of the open is imposed. -/
theorem local_of_two_values (hf : IsFinite A.act) (V : SchFT ℂ) (j : V.X ⟶ Z)
    [IsFinite j] [Etale j] (ej : j ≫ π = V.π) (U : V.X.Opens) (Y : SchFT ℂ)
    [Smooth Y.π] [IsProjective Y.π] [AlgebraicGeometry.IsIntegral Y.X]
    (dim : topologicalKrullDim Y.X = 1) (deg : 0 < degree (canonical Y.π))
    (g : U.toScheme ⟶ Y.X) (eg : g ≫ Y.π = U.ι ≫ V.π) {s : Set U.toScheme}
    (hc : _root_.IsPreconnected s) {x y : U.toScheme} (hx : x ∈ s) (hy : y ∈ s) (hne : g x ≠ g y) :
    LocalTarget A := by
  have : AlgebraicGeometry.IsNoetherian V.X := inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  exact Or.inr ⟨hf,V,j,inferInstance,inferInstance,ej,Y,inferInstance,inferInstance,inferInstance,
    dim ▸ zero_lt_one,CurvePeriod.big_of_degree Y.π dim deg,U,g,
    dominant_of_connected dim.le g hc hx hy hne,eg⟩

/-- Finiteness along one node passes to the normalized action, even when the
atlas source itself is not finite. This is the source pullback square. -/
theorem finite_normalized_action [GroupoidLaws D] (M : NormalModification A)
    (hf : IsFinite A.act) : IsFinite M.action.act := by
  let p := M.O.ι.fromNormalization
  let m := pullback.fst D.t (p ≫ a)
  have e : m ≫ D.s = (M.action.act ≫ p) ≫ a := by
    rw [Category.assoc]; exact M.action.source.symm
  let k := A.source_cartesian.lift m (M.action.act ≫ p) e
  have hk : IsPullback k M.action.act A.act p := by
    refine IsPullback.of_right ?_ (A.source_cartesian.lift_snd ..) A.source_cartesian
    rw [show k ≫ pullback.fst D.t a = m from A.source_cartesian.lift_fst ..]
    exact M.action.source_cartesian
  exact MorphismProperty.of_isPullback (P := @IsFinite) hk hf

/-- The non-equivariant cover can be supplied on the singular node itself.
The pullback still dominates the target: the projection to the supplied cover
is surjective, and dominance survives restricting to the specified open. -/
theorem normalized_of_local [GroupoidLaws D] (M : NormalModification A) (h : LocalTarget A) :
    ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  let p := M.O.ι.fromNormalization
  have hp : Surjective p := M.onto
  obtain ⟨hs,hd,_⟩ := M.smooth_window
  rcases h with ⟨U,Y,sm,pr,hi,g,dy,dk,hg,hu,inv,eg⟩ | ⟨hf,V,j,hj,het,ej,hV⟩
  · have : IsDominant (p ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance U
    have he : M.action.Equivariant A p := M.equivariant
    apply window_of_big M.action _ hs hd _ (he.saturated_preimage hu) Y dy dk ((p ∣_ U) ≫ g)
    · intro P r x y hxy
      have hc : Carries A.act r ((x ≫ (p ∣_ U)) ≫ U.ι) ((y ≫ (p ∣_ U)) ≫ U.ι) := by
        simpa only [Category.assoc,morphismRestrict_ι,p] using he hxy
      simpa only [Category.assoc] using inv hc
    · rw [Category.assoc,eg,morphismRestrict_ι_assoc]
  · obtain ⟨Y,sm,hi,pr,dy,dk,U,g,hg,eg⟩ := hV
    have := finite_normalized_action M hf
    let q := pullback.fst p j
    let k := pullback.snd p j
    have hk : Surjective k := MorphismProperty.of_isPullback (P := @Surjective)
      (IsPullback.of_hasPullback p j) hp
    have : IsDominant (k ∣_ U) := IsZariskiLocalAtTarget.restrict (P := @IsDominant) inferInstance U
    apply window_of_free_cover M.action _ hs hd q _ Y dy dk ((k ∣_ U) ≫ g)
    have eq : k ≫ j = q ≫ p := pullback.condition.symm
    rw [Category.assoc,eg,morphismRestrict_ι_assoc,← ej,← Category.assoc k,eq,Category.assoc]

theorem normalized_window [GroupoidLaws D] (M : NormalModification A) (e : π ≫ b = a ≫ D.p)
    (x : Z) (h : Detected (RelativeDiagonal.R₀ D b) (pullback.lift π a e x)) :
    ComplexWindow M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O) := by
  let p := M.O.ι.fromNormalization
  have := M.onto
  obtain ⟨w,hw⟩ := p.surjective x
  obtain ⟨hs,hd,_⟩ := M.smooth_window
  apply window_of_detected (b := b) M.action (p ≫ pullback.lift π a e) _ _ _ hs hd w
  · rw [Scheme.Hom.comp_apply,hw]; exact h
  · change _ ≫ pullback.fst b D.p = _
    rw [Category.assoc,pullback.lift_fst]
  · change _ ≫ pullback.snd b D.p = _
    rw [Category.assoc,pullback.lift_snd]

/-- Invisible nodes are bounded by chains in the undetected part of the
ambient atlas, not by the dimension of that atlas. -/
def ResidualCurves (R : Atlas (Sp ℂ)) : Prop :=
  ∀ ⦃x y z : R.U⦄, x < y → y < z → Detected R z

variable {X Y : Scheme.{0}}

theorem strict_image (f : X ⟶ Y) [IsClosedImmersion f] {x y : X} (h : x < y) :
    f x < f y := lt_of_le_not_ge (f.continuous.specialization_monotone h.le)
      (fun e ↦ h.not_ge (Scheme.le_iff_specializes.mpr
        (f.isClosedEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp e))))

theorem ResidualCurves.bound {R : Atlas (Sp ℂ)} (h : ResidualCurves R)
    (f : X ⟶ R.U) [IsClosedImmersion f] (miss : ∀ x, ¬ Detected R (f x)) :
    topologicalKrullDim X ≤ 1 := by
  apply (curve_order X).mpr
  intro y
  by_cases hy : IsMin y
  · exact Or.inl hy
  right
  unfold IsMin at hy
  push Not at hy
  obtain ⟨x,hx,hxy⟩ := hy
  intro z hz
  by_contra hn
  exact miss z (h (strict_image f (lt_of_le_not_ge hx hxy))
    (strict_image f (lt_of_le_not_ge hz hn)))

/-- Descend the curve bound along any faithfully flat morphism by two
successive generalizations; no formula for dimension under field extension. -/
theorem curve_bound_down (f : X ⟶ Y) [Flat f] [Surjective f]
    (hd : topologicalKrullDim X ≤ 1) : topologicalKrullDim Y ≤ 1 := by
  apply (curve_order Y).mpr
  intro y
  by_cases hy : IsMin y
  · exact Or.inl hy
  right
  unfold IsMin at hy
  push Not at hy
  obtain ⟨x,hx,hxy⟩ := hy
  obtain ⟨w,rfl⟩ := f.surjective x
  obtain ⟨v,hwv,rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hx)
  have hm := ((curve_order X).mp hd v).resolve_left (fun h ↦
    hxy (f.continuous.specialization_monotone (h (Scheme.le_iff_specializes.mpr hwv))))
  intro z hz
  obtain ⟨u,hvu,rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hz)
  exact f.continuous.specialization_monotone (hm (Scheme.le_iff_specializes.mpr hvu))

variable {K : IntermediateField ℚ ℂ} [NumberField K] [GroupoidLaws D]
    {c : Sp K ⟶ S} {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {C : AtlasAction D α z}
    [IsAffineHom D.p] [LocallyOfFiniteType D.p] [AlgebraicGeometry.IsReduced Z]
    [LocallyOfFiniteType z] {ρ : K →+* ℂ}

/-- This detects a K-node on *any* cartesian realization over the chosen
place, without invoking the period data or constructing a marked sheet. -/
theorem complex_of_image (M : NormalModification C) (hm : M.O = z.smoothLocus)
    (e : z ≫ c = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    {u : X ⟶ Z} {y : X ⟶ Sp ℂ} (sq : IsPullback u y z (Sp.map ρ))
    (ec : y ≫ Sp.map ρ ≫ c = (u ≫ α) ≫ D.p) (x : X)
    (h : Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ c)) (pullback.lift y (u ≫ α) ec x)) :
    M.Complex := by
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have := mono_prod_lift_of_relative_closed e
  have := mono_prod_lift_baseChange α sq
  obtain ⟨N,hn⟩ := (C.baseChange sq).normal_modification
  exact M.complex_of_place sq N hm hn (normalized_window N ec x h)

theorem complex_of_local (M : NormalModification C) (hm : M.O = z.smoothLocus)
    (e : z ≫ c = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    {u : X ⟶ Z} {y : X ⟶ Sp ℂ} (sq : IsPullback u y z (Sp.map ρ))
    (h : LocalTarget (C.baseChange sq)) : M.Complex := by
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have := mono_prod_lift_of_relative_closed e
  have := mono_prod_lift_baseChange α sq
  obtain ⟨N,hn⟩ := (C.baseChange sq).normal_modification
  exact M.complex_of_place sq N hm hn (normalized_of_local N h)

/-- The actual closed embedding, not an existentially chosen embedding. -/
def fibreMap (e : z ≫ c = α ≫ D.p) (ρ : K →+* ℂ) :
    pullback z (Sp.map ρ) ⟶ (RelativeDiagonal.R₀ D (Sp.map ρ ≫ c)).U :=
  pullback.lift (pullback.snd z (Sp.map ρ)) (pullback.fst z (Sp.map ρ) ≫ α)
    (by rw [← Category.assoc,← pullback.condition,Category.assoc,e,Category.assoc])

omit [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    [AlgebraicGeometry.IsReduced Z] [LocallyOfFiniteType z] in
theorem fibreMap_closed (e : z ≫ c = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    (ρ : K →+* ℂ) : IsClosedImmersion (fibreMap e ρ) := by
  unfold fibreMap
  exact node_relative_closed_baseChange e (IsPullback.of_hasPullback z (Sp.map ρ)) _

/-- A node without a complex window misses *all* invariant curve projections
at every complex place, including at its singular points. -/
theorem invisible (M : NormalModification C) (hm : M.O = z.smoothLocus)
    (e : z ≫ c = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    (bad : ¬ M.Complex) (ρ : K →+* ℂ) :
    ∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ c)) (fibreMap e ρ x) := by
  intro x h
  apply bad
  exact complex_of_image M hm e (IsPullback.of_hasPullback z (Sp.map ρ))
    (by rw [← Category.assoc,← pullback.condition,Category.assoc,e,Category.assoc]) x h

/-- If the projections have only residual curves, a failing positive node
is a curve over K and remains a curve in the chosen complex fibre. -/
theorem residual_dimensions (M : NormalModification C) (hm : M.O = z.smoothLocus)
    (e : z ≫ c = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    (hd : 0 < topologicalKrullDim Z) (bad : ¬ M.Complex) (ρ : K →+* ℂ)
    (h : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map ρ ≫ c))) :
    topologicalKrullDim Z = 1 ∧ topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) = 1 := by
  have := fibreMap_closed e ρ
  have hc := h.bound (fibreMap e ρ) (invisible M hm e bad ρ)
  let sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨_,hs,ht⟩ := field_fpqc ρ
  have := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hs
  have := MorphismProperty.of_isPullback (P := @Flat) sq.flip ht
  exact ⟨le_antisymm (curve_bound_down (pullback.fst z (Sp.map ρ)) hc)
    ((WithBot.one_le_iff_pos _).mpr hd),le_antisymm hc
    ((WithBot.one_le_iff_pos _).mpr (positive_field_pullback sq hd))⟩
end Nodes

/-! ## Joint fibres on closed points

No single map in the family need have finite fibres. In particular these
criteria apply to the different factors of a product. -/

/-- Uniform variant for checking the closed fibres: the auxiliary
finite étale map is onto, and the map from its source to the curve has
zero-dimensional fibres. The map `g` may have arbitrary relative dimension. -/
structure Global (R : Atlas (Sp ℂ)) extends ViaCover R where
  [onto : Surjective q]
  [small : LocallyQuasiFinite v]

section Family
attribute [local instance] Global.onto Global.small
variable {R : Atlas (Sp ℂ)} {I : Type*}

/-- For projections directly to projective curves use the identity. -/
def Global.direct (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π]
    [AlgebraicGeometry.IsIntegral Y.X] (dim : topologicalKrullDim Y.X = 1)
    (deg : 0 < degree (canonical Y.π)) (g : R.U ⟶ Y.X) (h : g ≫ Y.π = R.p)
    (transport : R.s ≫ g = R.t ≫ g ∨ IsFinite R.s) : Global R where
  Y := Y
  g := g
  «over» := h
  transport := transport
  V := Y.X
  q := 𝟙 _
  C := Y
  dim := dim
  deg := deg
  v := 𝟙 _
  base := rfl

/-- Lift a generalization via flatness. No field-valued section of the
auxiliary étale map or dominant component of the source is needed. -/
theorem Global.detects (p : Global R) {y : R.U} {z : p.Y.X} (h : z < p.g y) :
    Detected R y := by
  obtain ⟨u,rfl⟩ := p.q.surjective z
  obtain ⟨w,hw,he⟩ := Flat.generalizingMap p.q (Scheme.le_iff_specializes.mp h.le)
  have huw : u < w := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hw) fun e ↦
    h.not_ge (he ▸ p.q.continuous.specialization_monotone e)
  exact Or.inr ⟨p.toViaCover,w,he,p.v u,p.v.strictMono_of_locallyQuasiFinite huw⟩

/-- A projection contracts every specialization of an undetected point. -/
theorem Global.constant_below (p : Global R) {x y : R.U} (hy : ¬ Detected R y)
    (h : x ≤ y) : p.g x = p.g y := by
  have h₁ := p.g.continuous.specialization_monotone h
  have h₂ : p.g y ≤ p.g x := by
    by_contra hn
    exact hy (p.detects (lt_of_le_not_ge h₁ hn))
  exact ((Scheme.le_iff_specializes.mp h₂).antisymm (Scheme.le_iff_specializes.mp h₁)).eq

/-- Only closed points are tested. The index type need not be finite. -/
def joint (p : I → Global R) (x : R.U) : Set R.U :=
  {z | IsClosed {z} ∧ ∀ i, (p i).g z = (p i).g x}

/-- For every invisible point one *closed* joint fibre is dense in a set
containing the entire closure of that point. -/
theorem closure_in_joint [LocallyOfFiniteType R.p] (p : I → Global R)
    {y : R.U} (hy : ¬ Detected R y) :
    ∃ x : R.U, IsClosed {x} ∧ closure {y} ⊆ closure (joint p x) := by
  have := LocallyOfFiniteType.jacobsonSpace R.p
  have hd := (jacobsonSpace_iff R.U).mp inferInstance (isClosed_closure (s := {y}))
  have ne : (closure {y} ∩ closedPoints R.U).Nonempty :=
    closure_nonempty_iff.mp (by rw [hd]; exact (Set.singleton_nonempty y).closure)
  obtain ⟨x,hx,hc⟩ := ne
  refine ⟨x,hc,hd.ge.trans (closure_mono ?_)⟩
  rintro z ⟨hz,hcl⟩
  refine ⟨hcl,fun i ↦ ?_⟩
  exact ((p i).constant_below hy (Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hz))).trans
      ((p i).constant_below hy (Scheme.le_iff_specializes.mpr
        (specializes_iff_mem_closure.mpr hx))).symm

theorem separated_of_finite [LocallyOfFiniteType R.p] (p : I → Global R)
    (h : ∀ x : R.U, IsClosed {x} → (joint p x).Finite) : Separated R := by
  intro x y hxy
  by_contra hy
  obtain ⟨w,hw,sub⟩ := closure_in_joint p hy
  have hc : IsClosed (joint p w) := by
    rw [← (joint p w).biUnion_of_singleton]
    exact (h w hw).isClosed_biUnion fun z hz ↦ hz.1
  rw [hc.closure_eq] at sub
  have cy : IsClosed {y} := (sub (subset_closure rfl)).1
  have eq : x = y := (Scheme.le_iff_specializes.mp hxy.le).mem_closed cy rfl
  exact hxy.ne eq

/-- Separation up to groupoid arrows suffices: orbit finiteness is proved
from the étale source, not assumed for the family. -/
theorem separated_of_orbits [IsSFT R.p] (p : I → Global R)
    (h : ∀ x y : R.U, IsClosed {x} → IsClosed {y} → (∀ i, (p i).g y = (p i).g x) →
      ∃ r : R.R, R.s r = x ∧ R.t r = y) : Separated R := by
  have : LocallyQuasiFinite R.s :=
    Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified R.s
  have := AbsoluteAtlas.source_sft R
  apply separated_of_finite p
  intro x hx
  apply ((R.s.finite_preimage_singleton x).image R.t).subset
  rintro y ⟨hy,he⟩
  obtain ⟨r,hs,ht⟩ := h x y hx hy he
  exact ⟨r,hs,ht⟩

/-- More generally the closed points of each joint fibre may lie in a
curve (varying with the fibre). Only the curve case is then left. -/
theorem residual_of_fibres [LocallyOfFiniteType R.p] (p : I → Global R)
    (h : ∀ x : R.U, IsClosed {x} → ∃ (Y : Scheme.{0}) (j : Y ⟶ R.U),
      IsClosedImmersion j ∧ topologicalKrullDim Y ≤ 1 ∧ joint p x ⊆ Set.range j) :
    ResidualCurves R := by
  intro x y z hxy hyz
  by_contra hz
  obtain ⟨w,hw,sub⟩ := closure_in_joint p hz
  obtain ⟨Y,j,hj,hd,hsub⟩ := h w hw
  have hj' : closure {z} ⊆ Set.range j := sub.trans
    (closure_minimal hsub j.isClosedMap.isClosed_range)
  obtain ⟨a,ha⟩ := hj' (Scheme.le_iff_specializes.mp (hxy.le.trans hyz.le)).mem_closure
  obtain ⟨b,hb⟩ := hj' (Scheme.le_iff_specializes.mp hyz.le).mem_closure
  obtain ⟨c,hc⟩ := hj' (subset_closure rfl)
  have refl : ∀ {s t : Y}, j s < j t → s < t := by
    intro s t st
    exact lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      (j.isClosedEmbedding.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp st.le)))
      (fun e ↦ st.not_ge (j.continuous.specialization_monotone e))
  have ab : a < b := refl (by rw [ha,hb]; exact hxy)
  have bc : b < c := refl (by rw [hb,hc]; exact hyz)
  exact bc.not_ge (((curve_order Y).mp hd b).resolve_left (fun e ↦ ab.not_ge (e ab.le)) bc.le)

theorem residual_of_dim {R : Atlas (Sp ℂ)} (hd : topologicalKrullDim R.U ≤ 1) :
    ResidualCurves R := by
  intro x y z hxy hyz
  exact (hyz.not_ge (((curve_order R.U).mp hd y).resolve_left
    (fun e ↦ hxy.not_ge (e hxy.le)) hyz.le)).elim
end Family

open NumberField ZeroJoin OAI.NumberTheory.Transcendence.Arith
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut

section Arithmetic
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

include T in
/-- Use just the specified node, not a promise for every node in a chart.
There is no dimension, smoothness or connectedness test on this source. -/
theorem certificate_of_projection {Z : Scheme.{0}} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)]
    [AlgebraicGeometry.IsReduced Z] (hs : NodeSaturated D α z) (ρ : K →+* ℂ)
    (h : (∃ x, Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)) (fibreMap e ρ x)) ∨
      ∃ C : AtlasAction D α z, LocalTarget (C.baseChange (IsPullback.of_hasPullback z (Sp.map ρ)))) :
    HasAtlasCertificate D α z := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  obtain ⟨haZ,ht,_⟩ := node_affine_finiteType e
  have := node_isAffineHom e
  have := mono_prod_lift_of_relative_closed e
  rcases h with ⟨x,hx⟩ | ⟨C,h⟩
  · obtain ⟨C⟩ := atlasAction_of_saturated D α z (by
      intro P x y h₁ h₂
      apply (cancel_mono (prod.lift z α)).mp
      apply prod.hom_ext <;> simp only [Category.assoc,prod.lift_fst,prod.lift_snd,h₁,h₂]) hs
    obtain ⟨M,hm⟩ := C.normal_modification
    apply M.certificate_of_complex e
    exact Classical.byContradiction fun bad ↦ invisible M hm e bad ρ x hx
  · obtain ⟨M,hm⟩ := C.normal_modification
    exact M.certificate_of_complex e (complex_of_local M hm e (IsPullback.of_hasPullback z (Sp.map ρ)) h)

include T in
/-- No period map, choice of finite model or arithmetic coding of projections. -/
theorem condition_of_separated (ρ : K →+* ℂ)
    (h : Separated (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b))) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  apply chart_condition_of_complex T
  apply patches_of_connected
  intro Z z α e hc hr _ ht hd C _ M hm
  by_contra bad
  have := fibreMap_closed e ρ
  obtain ⟨x,y,hxy⟩ := (positive_pair _).mp
    (positive_field_pullback (IsPullback.of_hasPullback z (Sp.map ρ)) hd)
  exact invisible M hm e bad ρ y (h (strict_image (fibreMap e ρ) hxy))

include T in
/-- Failure of the *actual* search criterion gives a single connected
normalization problem over K. Its action and modification are fixed before
choosing any complex place, lift, finite quotient or patch. -/
theorem bad_connected (bad : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : IsAffine Z) (_ : LocallyOfFiniteType z) (_ : 0 < topologicalKrullDim Z)
      (C : AtlasAction D α z) (_ : C.SaturatedConnected) (M : NormalModification C),
      M.O = z.smoothLocus ∧ ¬ M.Complex := by
  have hn := mt (chart_condition_of_complex T (b := b)) bad
  have h := mt (patches_of_connected (D := D) (b := b)) hn
  simp only [not_forall] at h
  obtain ⟨Z,z,α,e,hc,hr,ha,ht,hd,C,hC,M,hm,fail⟩ := h
  exact ⟨Z,z,α,e,hc,hr,ha,ht,hd,C,hC,M,hm,fail⟩

attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction
local instance finiteReal {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    (P : PolarizedCover J) : FiniteDimensional ℝ P.W := FlagIsometry.finiteDimensional_real P.b

/-- The extra input, if the common fibres can contain curves. Unlike
`ConnectedTargets` it need only address curves not seen by any projection.
One can use any place for their RET target. -/
def InvisibleTargets (ρ : K →+* ℂ) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    topologicalKrullDim Z = 1 → topologicalKrullDim (pullback z (Sp.map ρ) : Scheme.{0}) = 1 →
    ∀ (C : AtlasAction D α z), C.SaturatedConnected →
    (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)) (fibreMap e ρ x)) →
    ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
        (P : PlaceSheet σ L z α l), QuotientTarget P.X.r

theorem condition_of_residual (ρ : K →+* ℂ)
    (h : ResidualCurves (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)))
    (ok : InvisibleTargets.{i} T b ρ) : CertificateCondition D b := by
  by_contra hn
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨Z,z,α,e,hc,hr,_,ht,hd,C,hC,M,hm,bad⟩ := bad_connected T b hn
  obtain ⟨hz,hy⟩ := residual_dimensions M hm e hd bad ρ h
  have miss := invisible M hm e bad ρ
  obtain ⟨σ,L,l,P,hP⟩ := ok Z z α e hz hy C hC miss
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  exact bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r hP))
end Arithmetic

/-! ## Curves over the ground field and arbitrary complex places -/
section Dimension
variable {X Y : Scheme.{0}}

/-- Use specializations, rather than generalizations, for a closed surjection. -/
private theorem curve_bound_closed (f : X ⟶ Y) [UniversallyClosed f] [Surjective f]
    (hd : topologicalKrullDim X ≤ 1) : topologicalKrullDim Y ≤ 1 := by
  apply (curve_order Y).mpr
  intro y
  by_cases hy : IsMax y
  · exact Or.inr hy
  left
  unfold IsMax at hy
  push Not at hy
  obtain ⟨z,hyz,hzy⟩ := hy
  obtain ⟨w,rfl⟩ := f.surjective z
  obtain ⟨v,hwv,rfl⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hyz)
  have hm := ((curve_order X).mp hd v).resolve_right (fun h ↦
    hzy (f.continuous.specialization_monotone (h (Scheme.le_iff_specializes.mpr hwv))))
  intro x hx
  obtain ⟨u,hvu,rfl⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hx)
  exact f.continuous.specialization_monotone (hm (Scheme.le_iff_specializes.mpr hvu))

private theorem finite_surj_spec {R A : Type} [CommRing R] [CommRing A] (g : R →+* A)
    (hg : Function.Injective g) (hf : g.Finite) : Surjective (Sp.map g) := by
  let := g.toAlgebra
  have : Module.Finite R A := hf
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  exact ⟨Algebra.IsIntegral.comap_surjective R A⟩

private theorem affine_dim (K : Type) [Field K] (n : ℕ) :
    topologicalKrullDim (AffineSpace (Fin n) (Sp K)) = n := by
  let j := AffineSpace.SpecIso (Fin n) (.of K)
  have e : topologicalKrullDim (AffineSpace (Fin n) (Sp K)) =
      topologicalKrullDim (Sp (MvPolynomial (Fin n) K)) :=
    le_antisymm j.hom.dim_le_of_locallyQuasiFinite j.inv.dim_le_of_locallyQuasiFinite
  rw [e,topologicalKrullDim_sp,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K),zero_add,Nat.card_fin]

/-- Noether normalization is used only to carry an upper bound through an
arbitrary field extension. In particular the map of fields need not be
algebraic. No geometric integrality or smoothness of the node is needed. -/
theorem curve_field_pullback {K L : Type} [Field K] [Field L] {ρ : K →+* L}
    {z : X ⟶ Sp K} {u : Y ⟶ X} {y : Y ⟶ Sp L} [IsAffine X] [LocallyOfFiniteType z]
    (sq : IsPullback u y z (Sp.map ρ)) (hd : topologicalKrullDim X = 1) :
    topologicalKrullDim Y = 1 := by
  have pos : 0 < topologicalKrullDim X := hd ▸ zero_lt_one
  refine le_antisymm ?_ ((WithBot.one_le_iff_pos _).mpr (positive_field_pullback sq pos))
  obtain ⟨x,_,_⟩ := (positive_pair _).mp pos
  let R : Type := Γ(X, ⊤)
  let i : Sp R ⟶ X := X.isoSpec.inv
  let := (Spec.preimage (i ≫ z)).hom.toAlgebra
  have e : Sp.map (algebraMap K R) = i ≫ z := Spec.map_preimage _
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      (show LocallyOfFiniteType (Sp.map (algebraMap K R)) from e.symm ▸ inferInstance))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x,trivial⟩⟩
  have : Nontrivial R := inferInstanceAs (Nontrivial Γ(X, ⊤))
  obtain ⟨n,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg K R
  let v := Sp.map g.toRingHom
  have : IsFinite v := (IsFinite.SpecMap_iff _).mpr hf
  have : Surjective v := finite_surj_spec g.toRingHom hg hf
  let j := AffineSpace.SpecIso (Fin n) (.of K)
  let f := X.isoSpec.hom ≫ v ≫ j.inv
  have he : f ≫ (AffineSpace (Fin n) (Sp K) ↘ Sp K) = z := by
    unfold f j v
    rw [Category.assoc,Category.assoc,AffineSpace.SpecIso_inv_over]
    change X.isoSpec.hom ≫ Sp.map g.toRingHom ≫ Sp.map (algebraMap K (MvPolynomial (Fin n) K)) = z
    have eq : g.toRingHom.comp (algebraMap K (MvPolynomial (Fin n) K)) = algebraMap K R :=
      g.comp_algebraMap
    rw [← Sp.map_comp,eq,e]
    exact X.isoSpec.hom_inv_id_assoc z
  have hn := curve_bound_closed f hd.le
  rw [affine_dim] at hn
  let t := AffineSpace.isPullback_map (n := Fin n) (Sp.map ρ)
  let w : u ≫ f ≫ (AffineSpace (Fin n) (Sp K) ↘ Sp K) = y ≫ Sp.map ρ := by rw [he,sq.w]
  let b := t.lift (u ≫ f) y w
  have sb : IsPullback u b f (AffineSpace.map (Fin n) (Sp.map ρ)) := by
    refine IsPullback.of_bot ?_ (t.lift_fst ..).symm t
    unfold b
    rw [t.lift_snd,he]
    exact sq
  have : IsFinite b := MorphismProperty.of_isPullback (P := @IsFinite) sb inferInstance
  exact b.dim_le_of_locallyQuasiFinite.trans ((affine_dim L n).le.trans hn)
end Dimension

/-! ## Counting finite-image centres rather than requiring whole active fibres

For any boundary subset `E` we apply logarithmic discrepancy to `E` itself,
not to the full boundary. If the RET canonical degree is nonpositive and
`a K + b (K + E)` has nonnegative degree on the base, then
`a * l * #active ≤ b * #preimage(E)`. The left counts *all* active points,
including those outside the chosen fibres. This does not identify the
nonextension locus with the infinite-monodromy locus. -/
open OAI.NumberTheory.Transcendence.Analytic CurvePeriod OrderComparison
open Positive.TransportAdapter PathGeneration.LocalSystem
open OAI.NumberTheory.Vojta.Geometry
section Counting
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (B : SheetModel π j test m)

/-- The reduced inverse image of any part of the boundary is SNC on a
curve, even when its unreduced inverse image has high multiplicities. -/
theorem sheet_snc_sub (hz : topologicalKrullDim B.Z.X = 1)
    {E : Set Y.X} (he : E ⊆ (Set.range j.hom)ᶜ) :
    SNC (B.μ.hom ≫ Y.π) (B.μ.hom ⁻¹' E) := by
  have := B.integral
  let P := B.boundary
  obtain ⟨y,hy⟩ := exists_off_snc B.snc
  have point (i : Fin P.n) {x : B.Z.X} (hx : x ∈ (P.J i).support) :
      x = (P.irred i).genericPoint := by
    have hg := (P.irred i).isGenericPoint_genericPoint (P.J i).support.isClosed
    have hm : IsMin (P.irred i).genericPoint := by
      refine ((curve_order B.Z.X).mp hz.le _).resolve_right fun h ↦ ?_
      have h' := h (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))
      have hy' := (Scheme.le_iff_specializes.mp h').trans (genericPoint_specializes y)
      exact hy ((P.support y).mpr ⟨i,hy'.mem_closed (P.J i).support.isClosed hg.mem⟩)
    have hx' := Scheme.le_iff_specializes.mpr (hg.specializes hx)
    exact ((Scheme.le_iff_specializes.mp (hm hx')).antisymm (hg.specializes hx)).eq
  let s := {i : Fin P.n | B.μ.hom (P.irred i).genericPoint ∈ E}
  have eq : locus P.J (Function.Embedding.subtype s) = B.μ.hom ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      rw [point i.val hi]
      exact i.property
    · intro hx
      obtain ⟨i,hi⟩ := (P.support _).mp (he hx)
      exact ⟨⟨i,show B.μ.hom (P.irred i).genericPoint ∈ E by rwa [← point i hi]⟩,hi⟩
  rw [← eq]
  exact snc P.hs _

/-- A discrepancy estimate counting distinct points over a chosen subset
only. The nonzero section is detected at the actual étale point. -/
theorem partial_log_cost [Smooth Y.π] [AlgebraicGeometry.IsIntegral Y.X]
    (hz : topologicalKrullDim B.Z.X = 1) {E : Set Y.X} (he : E ⊆ (Set.range j.hom)ᶜ)
    (hs : SNC Y.π E) :
    degree (B.μ.hom.lineMap (logCanonical Y.π E)) ≤
      degree (canonical B.Z.π) + ((B.μ.hom ⁻¹' E).ncard : ℤ) := by
  have := B.integral
  have := B.inc
  have := B.snc.smooth
  have : IsProjective (B.μ.hom ≫ Y.π) := by rw [B.μ.over]; exact B.proj
  have fin : (B.μ.hom ⁻¹' E).Finite := by
    refine Set.Finite.subset ?_ (Set.preimage_mono (f := B.μ.hom) he)
    rw [complement_of_square B.square]
    have := QuasiCompact.compactSpace_of_compactSpace B.Z.π
    have := LocallyOfFiniteType.isLocallyNoetherian B.Z.π
    exact Modification.finite_complement hz.le B.w.hom.isOpenEmbedding.isOpen_range B.dense
  have hsn := sheet_snc_sub B hz he
  obtain ⟨t,ht,hu⟩ := NC.discrepancy B.μ.hom hs.nc hsn.nc (constRdim _) (constRdim _)
  obtain ⟨x,hx⟩ := B.point
  have nz : t ≠ 0 := fun eq ↦ (hu x hx).ne_zero (congrFun eq x)
  let L := logCanonical (B.μ.hom ≫ Y.π) (B.μ.hom ⁻¹' E)
  let K := B.μ.hom.lineMap (logCanonical Y.π E)
  have hp : 0 ≤ degree (L / K) := by
    rw [degree_eq_zeros (B.μ.hom ≫ Y.π) hz ht nz]
    exact Int.natCast_nonneg _
  have hl := degree_mul (B.μ.hom ≫ Y.π) hz (L / K) K
  rw [div_mul_cancel] at hl
  have h := (le_add_of_nonneg_left hp).trans hl.ge
  unfold L logCanonical at h
  rw [degree_mul (B.μ.hom ≫ Y.π) hz, boundary_degree _ hz hsn fin,B.μ.over] at h
  exact h
end Counting

private theorem weighted_pull {Z Y : SchFT ℂ} [AlgebraicGeometry.IsIntegral Z.X]
    [AlgebraicGeometry.IsIntegral Y.X] [IsProjective Z.π] [IsProjective Y.π]
    (hz : topologicalKrullDim Z.X = 1) (hy : topologicalKrullDim Y.X = 1)
    (μ : Z ⟶ Y) [IsDominant μ.hom] (a b : ℕ) {E : Set Y.X} (hs : SNC Y.π E)
    (fin : E.Finite) (hn : 0 ≤ (a : ℤ) * degree (canonical Y.π) +
      (b : ℤ) * (degree (canonical Y.π) + (E.ncard : ℤ))) :
    0 ≤ (a : ℤ) * degree (μ.hom.lineMap (canonical Y.π)) +
      (b : ℤ) * degree (μ.hom.lineMap (logCanonical Y.π E)) := by
  have h : 0 ≤ degree (canonical Y.π ^ a * logCanonical Y.π E ^ b) := by
    rw [degree_mul Y.π hy,Higgs.curve_degree_pow Y.π hy,Higgs.curve_degree_pow Y.π hy,
      logCanonical,degree_mul Y.π hy,boundary_degree Y.π hy hs fin]
    exact hn
  have t := pull_nonnegative Z.π hz (β := Y.π) hy μ.hom h
  rw [map_mul,map_pow,map_pow,degree_mul Z.π hz,Higgs.curve_degree_pow Z.π hz,
    Higgs.curve_degree_pow Z.π hz] at t
  exact t

section RetCurve
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] WindowCompletion.sm WindowCompletion.proj WindowCompletion.inc
  WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel l)

/-- Count distinct centres, not parametrizations of the arcs. -/
def finiteCentres (E : Set X.W.T.X) : Set X.T.B.Z.X :=
  {x | X.T.B.μ.hom x ∈ E ∧ ∃ c : Arc X.T.B.μ (Set.range X.W.j.hom)ᶜ,
    (c.p 0).support = x ∧ ArcFinite X.W.j X.r.monodromy c}

theorem finiteCentres_eq (hd : topologicalKrullDim P.O.X = 1) {E : Set X.W.T.X}
    (he : E ⊆ (Set.range X.W.j.hom)ᶜ) :
    finiteCentres X E = X.T.B.μ.hom ⁻¹' E \ X.T.B.boundary.divisor := by
  ext x
  constructor
  · rintro ⟨hx,c,rfl,hc⟩
    exact ⟨hx,fun ha ↦ (X.active_iff_infinite hd c).mp ha hc⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨c,rfl⟩ := X.arc_through hd (he hx)
    exact ⟨hx,c,rfl,by_contra fun h ↦ ha ((X.active_iff_infinite hd c).mpr h)⟩

/-- The weighted inequality also applies when the base is not rational.
No hypothesis that any fibre is fully active occurs. -/
theorem active_bound (hd : topologicalKrullDim P.O.X = 1)
    (hz : degree (canonical X.T.B.Z.π) ≤ 0) {E : Set X.W.T.X}
    (he : E ⊆ (Set.range X.W.j.hom)ᶜ) (a b : ℕ)
    (hn : 0 ≤ (a : ℤ) * degree (canonical X.W.T.π) +
      (b : ℤ) * (degree (canonical X.W.T.π) + (E.ncard : ℤ))) :
    a * l * X.T.B.boundary.divisor.ncard ≤ b * (X.T.B.μ.hom ⁻¹' E).ncard := by
  have d := (X.curve_geometry hd).1
  have dy := (Resolved.etale_dim X.W.j).symm.trans hd
  have fin : (Set.range X.W.j.hom)ᶜ.Finite := by
    have := QuasiCompact.compactSpace_of_compactSpace X.W.T.π
    have := LocallyOfFiniteType.isLocallyNoetherian X.W.T.π
    exact Modification.finite_complement dy.le X.W.j.hom.isOpenEmbedding.isOpen_range X.W.dense
  have := dominant_of_etale_point X.T.B.point
  have hs := X.snc_subset hd he
  have hw := weighted_pull d dy X.T.B.μ a b hs (fin.subset he) hn
  have hl := (X.canonical_lower hd).trans hz
  have hr := (partial_log_cost X.T.B d he hs).trans (add_le_of_nonpos_left hz)
  have hl' := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg a)
  have hr' := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg b)
  rw [mul_add,mul_zero,mul_left_comm, mul_comm _ (l : ℤ)] at hl'
  apply Int.ofNat_le.mp
  push_cast
  linarith only [hw,hl',hr']

/-- Finite-image centres over `E` must compensate even for active points
outside these fibres. The second estimate is the corresponding proportion
on the inverse image, and involves no unknown number of active points. -/
theorem finite_cost (hd : topologicalKrullDim P.O.X = 1)
    (hz : degree (canonical X.T.B.Z.π) ≤ 0) {E : Set X.W.T.X}
    (he : E ⊆ (Set.range X.W.j.hom)ᶜ) (a b : ℕ)
    (hn : 0 ≤ (a : ℤ) * degree (canonical X.W.T.π) +
      (b : ℤ) * (degree (canonical X.W.T.π) + (E.ncard : ℤ))) :
    (a * l - b) * X.T.B.boundary.divisor.ncard ≤ b * (finiteCentres X E).ncard ∧
    (a * l - b) * (X.T.B.μ.hom ⁻¹' E).ncard ≤ a * l * (finiteCentres X E).ncard := by
  let W := X.T.B.μ.hom ⁻¹' E
  let D := X.T.B.boundary.divisor
  have fin := (X.curve_geometry hd).2
  have fw : W.Finite := fin.subset (by
    rw [← complement_of_square X.T.B.square]
    exact Set.preimage_mono he)
  have fd : D.Finite := fin.subset X.active_subset
  have sub : W ∩ D ⊆ W := Set.inter_subset_left
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub fw
  have eq' : W \ (W ∩ D) = W \ D := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [eq'] at eq
  have part : (W ∩ D).ncard ≤ D.ncard := Set.ncard_le_ncard Set.inter_subset_right fd
  have bound : a*l * D.ncard ≤ b * W.ncard := active_bound X hd hz he a b hn
  rw [finiteCentres_eq X hd he]
  constructor
  · have aux := Nat.mul_le_mul_left b part
    have h := congrArg (b * ·) eq
    rw [Nat.mul_add] at h
    rw [Nat.sub_mul]
    change a*l * D.ncard - b * D.ncard ≤ b * (W \ D).ncard
    omega
  · have aux := Nat.mul_le_mul_left (a*l) part
    have h := congrArg (a*l * ·) eq
    rw [Nat.mul_add] at h
    rw [Nat.sub_mul]
    change a*l * W.ncard - b * W.ncard ≤ a*l * (W \ D).ncard
    omega

theorem nonpositive_of_no_target (hd : topologicalKrullDim P.O.X = 1)
    (bad : ¬ QuotientTarget X.r) :
    degree (canonical X.W.T.π) ≤ 0 ∧ degree (canonical X.T.B.Z.π) ≤ 0 := by
  have dy := (Resolved.etale_dim X.W.j).symm.trans hd
  have dz := (X.curve_geometry hd).1
  constructor
  · have : IsDominant X.W.j.hom := ⟨X.W.dense⟩
    refine le_of_not_gt fun hp ↦ bad (quotient_of_base X ?_)
    exact OpenTarget.of_pair (X := P.O) (Y := X.W.T) (by rw [dy]; exact zero_lt_one)
      (big_of_degree X.W.T.π dy hp) (𝟙 _) X.W.j.hom (by rw [X.W.j.over,Category.id_comp])
  · refine le_of_not_gt fun hp ↦ bad (quotient_of_model X ?_)
    exact OpenTarget.of_pair (X := X.T.B.Z) (Y := X.T.B.Z) (by rw [dz]; exact zero_lt_one)
      (big_of_degree X.T.B.Z.π dz hp) (𝟙 _) (𝟙 _) rfl

/-- A numerical test on one actual model. The last alternative allows
finite monodromy on part of *every* chosen fibre, and counts centres
without multiplicities. No dominance, section or choice of a target is
included in this condition. -/
def Sparse : Prop :=
  0 < degree (canonical X.W.T.π) ∨
  (∃ (E : Set X.W.T.X) (_ : E ⊆ (Set.range X.W.j.hom)ᶜ) (a b : ℕ),
    0 ≤ (a : ℤ) * degree (canonical X.W.T.π) +
      (b : ℤ) * (degree (canonical X.W.T.π) + (E.ncard : ℤ)) ∧
    (b * (X.T.B.μ.hom ⁻¹' E).ncard < a * l * X.T.B.boundary.divisor.ncard ∨
     b * (finiteCentres X E).ncard < (a * l - b) * X.T.B.boundary.divisor.ncard ∨
     a * l * (finiteCentres X E).ncard < (a * l - b) * (X.T.B.μ.hom ⁻¹' E).ncard))

theorem target_of_sparse (hd : topologicalKrullDim P.O.X = 1) (h : Sparse X) : QuotientTarget X.r := by
  by_contra bad
  obtain ⟨hy,hz⟩ := nonpositive_of_no_target X hd bad
  rcases h with h | ⟨E,he,a,b,hn,h|h|h⟩
  · exact h.not_ge hy
  · exact h.not_ge (active_bound X hd hz he a b hn)
  · exact h.not_ge (finite_cost X hd hz he a b hn).1
  · exact h.not_ge (finite_cost X hd hz he a b hn).2

/-- At depth `l`, at least `(l-2)/l` of the points above *any* triple
must have finite local image in the absence of a target. In the rational
case one may take the entire actual nonextension locus. -/
theorem rational_fraction (hd : topologicalKrullDim P.O.X = 1)
    (bad : ¬ QuotientTarget X.r) (ht : TheoremSix.Prescribed.Translates G M)
    (iso : X.W.T ≅ projectiveLine) :
    let E := badSupport X.W.j F.period
    2 < E.ncard ∧
    ((E.ncard - 2) * l - 2) * X.T.B.boundary.divisor.ncard ≤ 2 * (finiteCentres X E).ncard ∧
    ((E.ncard - 2) * l - 2) * (X.T.B.μ.hom ⁻¹' E).ncard ≤
      (E.ncard - 2) * l * (finiteCentres X E).ncard := by
  obtain ⟨hy,_,h3⟩ := X.base_curve ht hd
  have h := h3 iso
  have hn := RationalLine.canonical_degree iso hy
  refine ⟨h,finite_cost X hd (nonpositive_of_no_target X hd bad).2
    (badSupport_subset X.W.j F.period) _ 2 ?_⟩
  rw [hn]
  push_cast
  omega

/-- Failure leaves a nonpositive compactification, not just the lack of
a particular choice of sections. With empty active locus even a single
nonconstant entire curve through the indicated point is forbidden.
Otherwise on a rational base the *number* of exceptional centres grows
at least linearly with prescribed depth, not just their proportion. -/
def Obstruction : Prop :=
  let E := badSupport X.W.j F.period
  degree (canonical X.W.T.π) ≤ 0 ∧ degree (canonical X.T.B.Z.π) ≤ 0 ∧
    ¬ Sparse X ∧
    (∀ _ : X.W.T ≅ projectiveLine, 2 < E.ncard ∧
      ((E.ncard - 2) * l - 2) * (X.T.B.μ.hom ⁻¹' E).ncard ≤
        (E.ncard - 2) * l * (finiteCentres X E).ncard) ∧
    ((X.T.B.boundary.divisor = ∅ ∧
      (∀ c : Arc X.T.B.μ (Set.range X.W.j.hom)ᶜ, ArcFinite X.W.j X.r.monodromy c) ∧
      (0 ≤ degree (canonical X.W.T.π) → degree (canonical X.T.B.Z.π) = 0) ∧
      ∃ x : X.T.B.C.ratPt, ∀ u : ℂ → X.T.B.Z.ratPt, (∀ z, HolAt u z) →
        X.T.B.w.pt x ∈ Set.range u → ∀ i j, u i = u j) ∨
     (degree (canonical X.W.T.π) < 0 ∧
      (∃ c : Arc X.T.B.μ (Set.range X.W.j.hom)ᶜ, ¬ ArcFinite X.W.j X.r.monodromy c) ∧
      ∀ _ : X.W.T ≅ projectiveLine, l ≤ 2 * (finiteCentres X E).ncard + 2))

open scoped TensorProduct in
theorem obstruction_of_curve (hd : topologicalKrullDim P.O.X = 1) (hl : 0 < l)
    (ht : TheoremSix.Prescribed.Translates G M)
    {u : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (hc : PureFrameGrading.Compatible u G F.A F.q)
    (bad : ¬ QuotientTarget X.r) : Obstruction X := by
  let E := badSupport X.W.j F.period
  obtain ⟨hy,hm⟩ := nonpositive_of_no_target X hd bad
  have frac := rational_fraction X hd bad ht
  refine ⟨hy,hm,mt (target_of_sparse X hd) bad,fun e ↦ ⟨(frac e).1,(frac e).2.2⟩,?_⟩
  by_cases he : X.T.B.boundary.divisor = ∅
  · left
    refine ⟨he,?_,?_,?_⟩
    · intro c
      by_contra h
      have hx := (X.active_iff_infinite hd c).mpr h
      exact Set.eq_empty_iff_forall_notMem.mp he _ hx
    · intro hk
      have ht := X.canonical_lower_of_nonnegative hd hk
      rw [he,Set.ncard_empty,Nat.cast_zero,zero_mul] at ht
      exact le_antisymm hm ht
    · obtain ⟨x,hx⟩ := X.active_entire hc hd
      exact ⟨x,fun u hu hit ↦ hx u hu hit (fun _ ↦ Set.eq_empty_iff_forall_notMem.mp he _)⟩
  right
  have ha : 0 < X.T.B.boundary.divisor.ncard :=
    (Set.ncard_pos ((X.curve_geometry hd).2.subset X.active_subset)).mpr (Set.nonempty_iff_ne_empty.mpr he)
  refine ⟨?_,?_,?_⟩
  · refine lt_of_not_ge fun hk ↦ ?_
    have ht := (X.canonical_lower_of_nonnegative hd hk).trans hm
    exact (mul_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hl)).not_ge ht
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    rw [← X.infinite_centres hd] at hx
    obtain ⟨c,_,hc⟩ := hx
    exact ⟨c,hc⟩
  · intro e
    obtain ⟨h3,hcost,_⟩ := frac e
    have h1 := Nat.le_mul_of_pos_left l (show 0 < E.ncard - 2 from Nat.sub_pos_of_lt h3)
    have h2 := (Nat.le_mul_of_pos_right _ ha).trans hcost
    change (E.ncard - 2) * l - 2 ≤ 2 * (finiteCentres X E).ncard at h2
    change l ≤ 2 * (finiteCentres X E).ncard + 2
    omega
end RetCurve

/-! ## Obstructions on a single arithmetic node -/
section Curves
attribute [local instance] NormalModification.qc PlaceSheet.affine PlaceSheet.ft PlaceSheet.closed
  PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV PolarizedCover.modV PolarizedCover.finV
  PolarizedCover.count PolarizedCover.flagAction finiteReal WindowCompletion.sm WindowCompletion.proj
  WindowCompletion.inc WindowCompletion.integral SheetModel.integral SheetModel.proj SheetModel.smooth
  FinitePatch.irr FinitePatch.sm
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

/-- Either impose a dimension bound on the ground field atlas itself, or
allow arbitrarily high dimension and bound only the undetected locus. -/
def SmallRemainder (ρ : K →+* ℂ) : Prop :=
  topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 1 ∨
  ResidualCurves (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b))

/-- For the surviving curves test only cardinalities and degrees on one
sheet. The embedding used for this test need not be the one used for
projections; in particular the choice can vary with the K-node. -/
def SparseCurves (ρ : K →+* ℂ) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    topologicalKrullDim Z = 1 → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)) (fibreMap e ρ x)) →
    ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
        (P : PlaceSheet σ L z α l), Sparse P.X

omit [NumberField K] in
/-- The dimension test on the complex patch is a theorem, not an input. -/
theorem invisible_targets_of_sparse (ρ : K →+* ℂ) (h : SparseCurves.{i} T b ρ) :
    InvisibleTargets.{i} T b ρ := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  intro Z z α e hc hr hz _ C hC miss
  obtain ⟨haZ,hftZ,_⟩ := node_affine_finiteType e
  obtain ⟨σ,L,l,P,hP⟩ := h Z z α e hz C hC miss
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  have hY := curve_field_pullback P.sq hz
  have hQ := P.N.curve_patch P.ec P.C P.Q P.hQ hY
  exact ⟨σ,L,l,P,target_of_sparse P.X hQ hP⟩

include T in
theorem failing_curve (ρ : K →+* ℂ) (h : SmallRemainder (D := D) b ρ)
    (hn : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : IsAffine Z) (_ : LocallyOfFiniteType z) (C : AtlasAction D α z)
      (_ : C.SaturatedConnected) (M : NormalModification C),
      topologicalKrullDim Z = 1 ∧ M.O = z.smoothLocus ∧ ¬ M.Complex ∧
      ∀ σ : K →+* ℂ, topologicalKrullDim (pullback z (Sp.map σ) : Scheme.{0}) = 1 ∧
        ∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)) (fibreMap e σ x) := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨Z,z,α,e,hc,hr,haZ,ht,hd,C,hC,M,hm,bad⟩ := bad_connected T b hn
  have hz : topologicalKrullDim Z = 1 := by
    rcases h with h | h
    · exact le_antisymm ((pullback.lift z α e).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans h)
        ((WithBot.one_le_iff_pos _).mpr hd)
    · exact (residual_dimensions M hm e hd bad ρ h).1
  exact ⟨Z,z,α,e,hc,hr,haZ,ht,C,hC,M,hz,hm,bad,fun σ ↦
    ⟨curve_field_pullback (IsPullback.of_hasPullback z (Sp.map σ)) hz,invisible M hm e bad σ⟩⟩

theorem condition_of_sparse (ρ : K →+* ℂ) (h : SmallRemainder (D := D) b ρ)
    (ok : SparseCurves.{i} T b ρ) : CertificateCondition D b := by
  by_contra hn
  obtain ⟨Z,z,α,e,hc,hr,_,ht,C,hC,M,hz,hm,bad,miss⟩ := failing_curve T b ρ h hn
  obtain ⟨σ,L,l,P,hP⟩ := invisible_targets_of_sparse T b ρ ok Z z α e hz (miss ρ).1 C hC (miss ρ).2
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  exact bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r hP))


/-- No common projection or place is required. Test the curve cost only if
neither the ambient atlas nor the node itself admits a projection at *any*
place. Only action-connected K-nodes are quantified over. -/
def Nodewise : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → ∀ C : AtlasAction D α z, C.SaturatedConnected →
    (∀ ρ : K →+* ℂ, (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)) (fibreMap e ρ x)) ∧
      ¬ LocalTarget (C.baseChange (IsPullback.of_hasPullback z (Sp.map ρ)))) →
    topologicalKrullDim Z = 1 ∧ ∃ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
      ∃ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ)
        (P : PlaceSheet σ L z α l), Sparse P.X

theorem condition_of_nodewise (h : Nodewise.{i} T b) : CertificateCondition D b := by
  by_contra hn
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨Z,z,α,e,hc,hr,haZ,ht,hd,C,hC,M,hm,bad⟩ := bad_connected T b hn
  obtain ⟨hz,σ,L,l,P,hP⟩ := h Z z α e hd C hC fun ρ ↦ ⟨invisible M hm e bad ρ,
    fun h ↦ bad (complex_of_local M hm e (IsPullback.of_hasPullback z (Sp.map ρ)) h)⟩
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  have hdQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  exact bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r
    (target_of_sparse P.X hdQ hP)))

attribute [local instance] RealLocalLift.addW RealLocalLift.modW RealLocalLift.normV
  RealLocalLift.modV RealLocalLift.finV RealLocalLift.count

include T in
/-- One and the same action-connected K-curve works at all places. No
extra assumption that a sheet can be chosen, nor that the complex pullback
is a curve, is required at any positive depth. -/
theorem curve_obstructions (ρ : K →+* ℂ) (h : SmallRemainder (D := D) b ρ)
    (hn : ¬ CertificateCondition D b) :
    ∃ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
      (_ : IsClosedImmersion (pullback.lift z α e)) (_ : AlgebraicGeometry.IsReduced Z)
      (C : AtlasAction D α z), C.SaturatedConnected ∧ topologicalKrullDim Z = 1 ∧
      ∀ σ : K →+* ℂ, letI := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
        (∀ x, ¬ Detected (RelativeDiagonal.R₀ D (Sp.map σ ≫ b)) (fibreMap e σ x)) ∧
        ¬ LocalTarget (C.baseChange (IsPullback.of_hasPullback z (Sp.map σ))) ∧
        ∀ (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map σ ≫ b))) (l : ℕ), 0 < l →
        Nonempty (PlaceSheet σ L z α l) ∧ ∀ P : PlaceSheet σ L z α l, Obstruction P.X := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  obtain ⟨Z,z,α,e,hc,hr,haZ,ht,C,hC,M,hz,hm,bad,miss⟩ := failing_curve T b ρ h hn
  have hd : 0 < topologicalKrullDim Z := hz ▸ zero_lt_one
  have hs : NodeSaturated D α z := (nodeSaturated_iff D α z).mpr ⟨C.act,C.over,C.source⟩
  refine ⟨Z,z,α,e,hc,hr,C,hC,hz,?_⟩
  intro σ
  let := ChartFiniteType.pullback_sft T (Sp.map σ ≫ b)
  refine ⟨(miss σ).2,fun h ↦ bad (complex_of_local M hm e (IsPullback.of_hasPullback z (Sp.map σ)) h),?_⟩
  intro L l hl
  have sq := IsPullback.of_hasPullback z (Sp.map σ)
  refine ⟨⟨(exists_place_sheet (D := D) (b := b) (z := z) (α := α) σ L e hd hs sq l).choose⟩,?_⟩
  intro P
  have hdQ := P.N.curve_patch P.ec P.C P.Q P.hQ (curve_field_pullback P.sq hz)
  apply obstruction_of_curve P.X hdQ hl L.cover.curve_translates
    (PureFrameTate.selected_compatible L.charts (P.N.frameOn P.ec P.C P.Q P.hQ L.cover))
  exact fun ht ↦ bad (P.complex_of_window M hm (window_of_quotient P.N P.ec P.C P.Q P.X.r ht))
end Curves

/-! ## One program on the original arithmetic alphabet -/
/-- Exactly the arithmetic alphabet and answer of Theorem 3.2. The
separating case does not require a lift; otherwise the model test only
concerns the residual invisible curves. -/
def EnumeratesWithProjections (g : PlaceRaw.Input →. Reply) : Prop :=
  ∀ (c : PlaceRaw.Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : PlaceInput.Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      (Nodewise.{i} T h.generic ∨ ∃ ρ : K →+* ℂ, Separated (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)) ∨
        SmallRemainder (D := D) h.generic ρ ∧ SparseCurves.{i} T h.generic ρ) →
        ∃! l, PlaceBoundary.Answer g c T t.present h.generic l

theorem enumerates_of_projections {g : PlaceRaw.Input →. Reply}
    (hg : EnumeratesWithCertificates.{u,v} g) : EnumeratesWithProjections.{u,v,i} g := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE ok
  apply hg c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
  rcases ok with localNodes | ⟨ρ,sep | ⟨small,hs⟩⟩
  · exact condition_of_nodewise T h.generic localNodes
  · exact condition_of_separated T h.generic ρ sep
  · exact condition_of_sparse T h.generic ρ small hs

/-- The same program and counter work for all these presentations, not
one program for each family of projections. -/
theorem projection_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧ EnumeratesWithProjections.{u,v,i} g := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  exact ⟨g,hg,hc,he,enumerates_of_projections he⟩

#print axioms dominant_at
#print axioms dominant_of_connected
#print axioms local_of_two_values
#print axioms markedAction
#print axioms marked_equivariant
#print axioms finite_action
#print axioms window_of_free_cover
#print axioms window_via_cover
#print axioms window_of_detected
#print axioms finite_normalized_action
#print axioms normalized_of_local
#print axioms complex_of_local
#print axioms certificate_of_projection
#print axioms complex_of_image
#print axioms residual_dimensions
#print axioms separated_of_finite
#print axioms separated_of_orbits
#print axioms residual_of_fibres
#print axioms condition_of_separated
#print axioms condition_of_residual
#print axioms curve_field_pullback
#print axioms partial_log_cost
#print axioms active_bound
#print axioms finite_cost
#print axioms target_of_sparse
#print axioms rational_fraction
#print axioms obstruction_of_curve
#print axioms curve_obstructions
#print axioms condition_of_sparse
#print axioms condition_of_nodewise
#print axioms projection_enumeration

end Positive.Whole.ConnectedCurve
end

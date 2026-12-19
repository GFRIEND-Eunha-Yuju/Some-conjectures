import WholePartAction
import WholeCompleteAction
import WholeCommonWindow
import RegularCover

/-! # A window on the RET cover of a selected part

Keep the *given* RET model when algebraizing the comparison on a finite
window. Its second projection is surjective by base change. The arrow law
of the comparison makes it invariant, first on complex points, then on all
scheme-valued tests. Complete just the missing components by the identity.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open Positive.Active Positive.PathGeneration Positive.TransportAdapter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume

namespace Positive.Whole
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

namespace PartWindow
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} (P : FinitePatch J)
  {V X Y : SchFT ℂ} (q : V ⟶ J.obj) [Etale q.hom]
  {act : J.arr.ratPt → V.ratPt → V.ratPt}
  {B : Window J.source J.target P.T.ratPt P.O.ratPt}
  (ho : B.obj = P.v.pt) (hb : B.base = P.g.pt)
  (τ : Y ⟶ P.O) [Etale τ.hom]
  (Δ : B.Comparison q.pt act (τ.pt : Y.ratPt → P.O.ratPt))

include ho hb in
/-- Unlike `Spreads`, retain both the specified cover and the fibre formula. -/
theorem algebraize [IsFinite q.hom] [IsFinite τ.hom] (r : X ⟶ P.T) (i : X ⟶ V)
    (sq : IsPullback r.hom i.hom P.v.hom q.hom) :
    ∃ k : X ⟶ Y, IsPullback r.hom k.hom P.g.hom τ.hom ∧
      ∀ x : X.ratPt, ∃ h : τ.pt (k.pt x) = B.base (r.pt x),
        (Δ.fiber (r.pt x) ⟨k.pt x,h⟩).val = i.pt x := by
  let Z : SchFT ℂ := ⟨pullback P.g.hom τ.hom, pullback.fst _ _ ≫ P.T.π⟩
  let s : Z ⟶ P.T := ⟨pullback.fst _ _,rfl⟩
  let j : Z ⟶ Y := ⟨pullback.snd P.g.hom τ.hom,by
    change pullback.snd P.g.hom τ.hom ≫ Y.π = pullback.fst _ _ ≫ P.T.π
    rw [← τ.over,← P.g.over,pullback.condition_assoc]⟩
  have sz : IsPullback s.hom j.hom P.g.hom τ.hom := IsPullback.of_hasPullback _ _
  have : Etale r.hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have : IsFinite r.hom := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip inferInstance
  have : Etale s.hom := MorphismProperty.of_isPullback (P := @Etale) sz.flip inferInstance
  have : IsFinite s.hom := MorphismProperty.of_isPullback (P := @IsFinite) sz.flip inferInstance
  obtain ⟨u,hu⟩ := analyticPullback P.v q r i sq
  obtain ⟨v,hv⟩ := analyticPullback P.g τ s j sz
  let e := Δ.pullbackHomeomorph (d := P.v.pt) (P.g.continuous_pt _)
    (HolIsoAt.isLocalHomeomorph τ.holIsoAt_pt).isOpenMap
    (HolIsoAt.isLocalHomeomorph q.holIsoAt_pt).isLocallyInjective id continuous_id
    (congrFun hb) (congrFun ho)
  let d := (u.trans e).trans v.symm
  have ed (x : X.ratPt) : v (d x) = e (u x) := v.apply_symm_apply _
  have hd (x : X.ratPt) : r.pt x = s.pt (d x) := by
    rw [← (hu x).1, ← (hv (d x)).1,ed]; rfl
  obtain ⟨b,⟨hs,hp⟩,_⟩ := ret_equiv r s d hd
  let a : X.X ≅ Z.X := ⟨b.hom.hom,b.inv.hom,
    congrArg (fun t : X ⟶ X => t.hom) b.hom_inv_id,
    congrArg (fun t : Z ⟶ Z => t.hom) b.inv_hom_id⟩
  have hf : a.hom ≫ s.hom = r.hom := congrArg SFT.Hom.hom hs
  refine ⟨b.hom ≫ j, IsPullback.of_iso_pullback ⟨?_⟩ a hf rfl, ?_⟩
  · change r.hom ≫ P.g.hom = (a.hom ≫ j.hom) ≫ τ.hom
    rw [← hf,Category.assoc,sz.w,Category.assoc]
  · intro x
    rw [SFT.pt_comp,hp,← (hv (d x)).2,ed,← (hu x).1,← (hu x).2]
    have h : q.pt (u x).val.2 = B.obj (u x).val.1 :=
      (u x).property.symm.trans (congrFun ho _).symm
    exact ⟨(e (u x)).property.symm.trans (congrFun hb _).symm,
      congrArg Subtype.val ((Δ.fiber (u x).val.1).apply_symm_apply ⟨(u x).val.2,h⟩)⟩

variable [IsSeparated q.hom]

/-- Test the arrow equation on the finite-type scheme of pairs of window
points linked by the actual RET action. This does not require reduced tests. -/
theorem invariant_of_sft (laws : J.Laws q.pt act) (i : X ⟶ V) (k : X ⟶ Y)
    (test : ∀ {T : SchFT ℂ} (u : T ⟶ J.arr) (x y : T ⟶ X)
      (h : (x ≫ i) ≫ q = u ≫ J.src), laws.lift u (x ≫ i) h = y ≫ i → x ≫ k = y ≫ k)
    {T : Scheme.{0}} (u : T ⟶ R.R) (x y : T ⟶ X.X)
    (h : (x ≫ i.hom) ≫ q.hom = u ≫ R.s)
    (w : J.run laws u (x ≫ i.hom) h = y ≫ i.hom) : x ≫ k.hom = y ≫ k.hom := by
  let r := pullback.fst J.src (i ≫ q)
  let a := pullback.snd J.src (i ≫ q)
  have ha : (a ≫ i) ≫ q = r ≫ J.src := (Category.assoc _ _ _).trans pullback.condition.symm
  let L := laws.lift r (a ≫ i) ha
  let m := pullback.fst L i
  let b := pullback.snd L i
  have hm : ((m ≫ a) ≫ i) ≫ q = (m ≫ r) ≫ J.src := by
    rw [Category.assoc m a,Category.assoc m (a ≫ i),ha,Category.assoc m r]
  have hl : laws.lift (m ≫ r) ((m ≫ a) ≫ i) hm = b ≫ i := by
    simp only [Category.assoc m a]
    rw [← laws.lift_natural r (a ≫ i) ha m]
    exact pullback.condition
  have he := congrArg SFT.Hom.hom (test _ _ _ hm hl)
  let sq := SFT.pullback_hom J.src (i ≫ q)
  let t := sq.lift u x (by rw [SFT.comp_hom,← Category.assoc]; exact h.symm)
  have tr : t ≫ r.hom = u := IsPullback.lift_fst ..
  have ta : t ≫ a.hom = x := IsPullback.lift_snd ..
  have tl : t ≫ L.hom = y ≫ i.hom := by
    simp only [show L.hom = _ from (J.run_lift laws _ _ ha).symm,J.pre_run,SFT.comp_hom,
      ← Category.assoc t a.hom,tr,ta]
    exact w
  let v := (SFT.pullback_hom L i).lift t y tl
  have vm : v ≫ m.hom = t := IsPullback.lift_fst ..
  have vb : v ≫ b.hom = y := IsPullback.lift_snd ..
  have hw := congrArg (fun g => v ≫ g) he
  simpa only [SFT.comp_hom,← Category.assoc,vm,ta,vb] using hw

include ho in
/-- The comparison's arrow law, together with the coarse orbit equation,
identifies both maps into the finite cover of the quotient. -/
theorem invariant (laws : J.Laws q.pt act) (r : X ⟶ P.T) (i : X ⟶ V)
    (sq : IsPullback r.hom i.hom P.v.hom q.hom) (k : X ⟶ Y)
    (sk : IsPullback r.hom k.hom P.g.hom τ.hom)
    (hk : ∀ x : X.ratPt, ∃ h : τ.pt (k.pt x) = B.base (r.pt x),
      (Δ.fiber (r.pt x) ⟨k.pt x,h⟩).val = i.pt x)
    {T : Scheme.{0}} (u : T ⟶ R.R) (x y : T ⟶ X.X)
    (h : (x ≫ i.hom) ≫ q.hom = u ≫ R.s)
    (w : J.run laws u (x ≫ i.hom) h = y ≫ i.hom) : x ≫ k.hom = y ≫ k.hom := by
  apply invariant_of_sft q laws i k _ u x y h w
  intro T t a b ha he
  have ht := (laws.lift_spec t (a ≫ i) ha).1
  rw [he] at ht
  have hv : r ≫ P.v = i ≫ q := SFT.Hom.ext sq.w
  have hs : t ≫ J.src = (a ≫ r) ≫ P.v := by
    rw [← ha,Category.assoc a,Category.assoc a,hv]
  have hd : t ≫ J.tgt = (b ≫ r) ≫ P.v := by
    rw [← ht,Category.assoc b,Category.assoc b,hv]
  have hg : (a ≫ r) ≫ P.g = (b ≫ r) ≫ P.g := SFT.Hom.ext
    (P.orbit.inv t.hom _ _ (congrArg SFT.Hom.hom hs) (congrArg SFT.Hom.hom hd))
  have hw : (a ≫ k) ≫ τ = (b ≫ k) ≫ τ := by
    have eq : r ≫ P.g = k ≫ τ := SFT.Hom.ext sk.w
    simpa only [Category.assoc,eq] using hg
  apply ret_faithful τ _ _ hw
  intro z
  obtain ⟨ha',ea⟩ := hk (a.pt z)
  obtain ⟨hb',eb⟩ := hk (b.pt z)
  have ha'' : τ.pt (k.pt (a.pt z)) = B.base (r.pt (b.pt z)) := by
    rw [← hb']
    simpa only [SFT.pt_comp] using congrArg (fun g : T ⟶ P.O => g.pt z) hw
  have hs' : J.source (t.pt z) = B.obj (r.pt (a.pt z)) := by
    rw [ho]
    simpa only [SFT.pt_comp] using congrArg (fun g : T ⟶ J.obj => g.pt z) hs
  have hd' : J.target (t.pt z) = B.obj (r.pt (b.pt z)) := by
    rw [ho]
    simpa only [SFT.pt_comp] using congrArg (fun g : T ⟶ J.obj => g.pt z) hd
  have eq := Δ.arrow _ _ _ hs' hd' _ ha' ha''
  have hl := (laws.lift_spec t (a ≫ i) ha).2 z
  rw [he,SFT.pt_comp,SFT.pt_comp] at hl
  rw [ea,← hl,← eb] at eq
  exact congrArg Subtype.val ((Δ.fiber _).injective (Subtype.ext eq.symm))

end PartWindow

namespace NormalModification
attribute [local instance] NormalModification.qc
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ}
  {b : Sp ℂ ⟶ S} {A : AtlasAction D a π} (M : NormalModification A)
  [IsAffine Z] [GroupoidLaws D] (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π]
  (C : Positive.Active.Part (M.complex e))
  {E G : Type} [TopologicalSpace E] [Group G]
  {f : E → C.complex.obj.ratPt} {d : G → E → E} {l : C.complex.arr.ratPt → E → E}
  {z : E} {H : Subgroup G} {c : Q478.Cover.FiniteImage H}
  (W : C.complex.ActionModel f d l z c) (P : FinitePatch C.complex)

local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization
local notation "q" => W.cover.hom
local notation "Q" => (q ≫ C.e.hom)
local notation "B₀" => (M.partAction e C W)

/-- Saturation uses the arrows of the atlas, not connectedness of the cover. -/
theorem part_window_saturated : (B₀).Saturated (q ⁻¹ᵁ P.v.hom.opensRange) := by
  have hs : (B₀).act ≫ q = M.partArrow e C W ≫ C.atlas.s := M.partOperator_source e C W
  unfold AtlasAction.Saturated
  rw [← Scheme.Hom.comp_preimage,hs,← Scheme.Hom.comp_preimage,
    ← M.partArrow_target e C W]
  ext x
  exact P.orbit.sat (M.partArrow e C W x)

/-- The literal inverse image of the window in the given model, with its
cartesian square. -/
theorem part_window_pullback :
    ∃ r : (q ⁻¹ᵁ P.v.hom.opensRange).toScheme ⟶ P.T.X,
      IsPullback r (q ⁻¹ᵁ P.v.hom.opensRange).ι P.v.hom q := by
  have hr : Set.range ((q ⁻¹ᵁ P.v.hom.opensRange).ι ≫ q) ⊆ Set.range P.v.hom := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  exact ⟨_,IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ hr).symm
    (q ⁻¹ᵁ P.v.hom.opensRange).opensRange_ι.symm⟩

/-- The unadorned coarse window works for every model, without a comparison
or a general type assumption. In fact the map is surjective. -/
theorem part_window_coarse :
    ∃ g : (q ⁻¹ᵁ P.v.hom.opensRange).toScheme ⟶ P.O.X,
      IsFinite g ∧ Etale g ∧ Surjective g ∧ (B₀).Invariant (q ⁻¹ᵁ P.v.hom.opensRange) g ∧
      g ≫ P.O.π = (q ⁻¹ᵁ P.v.hom.opensRange).ι ≫ Q ≫ p ≫ π := by
  obtain ⟨r,sq⟩ := M.part_window_pullback e C W P
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  have : IsFinite r := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip inferInstance
  have : Etale r := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  refine ⟨r ≫ P.g.hom,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro T t x y hc
    obtain ⟨u,_,hy,hx⟩ := (M.partAction_graph e C W t _ _).mp hc
    have ht := C.complex.run_target W.laws u _ hy
    rw [hx] at ht
    rw [← Category.assoc y,← Category.assoc x]
    exact P.orbit.inv u _ _ (by rw [Category.assoc y,sq.w,← Category.assoc,hy])
      (by rw [Category.assoc x,sq.w,← Category.assoc,ht])
  · rw [Category.assoc,P.g.over,← P.v.over,← Category.assoc,sq.w,Category.assoc,
      W.cover.over,(M.partProjection_spec e C W).1]

/-- Algebraize the *specified* comparison, not a newly chosen realization.
The map to `Y` is the base change of the finite étale quotient chart. -/
theorem part_window_comparison {B : Window C.complex.source C.complex.target P.T.ratPt P.O.ratPt}
    (ho : B.obj = P.v.pt) (hb : B.base = P.g.pt)
    {Y : SchFT ℂ} (τ : Y ⟶ P.O) [IsFinite τ.hom] [Etale τ.hom]
    (Δ : B.Comparison W.cover.pt W.act (τ.pt : Y.ratPt → P.O.ratPt)) :
    ∃ g : (q ⁻¹ᵁ P.v.hom.opensRange).toScheme ⟶ Y.X,
      IsFinite g ∧ Etale g ∧ Surjective g ∧ (B₀).Invariant (q ⁻¹ᵁ P.v.hom.opensRange) g ∧
      g ≫ Y.π = (q ⁻¹ᵁ P.v.hom.opensRange).ι ≫ Q ≫ p ≫ π := by
  obtain ⟨v,sq⟩ := M.part_window_pullback e C W P
  let U := q ⁻¹ᵁ P.v.hom.opensRange
  have : IsSFT (U.ι ≫ W.V.π) := by constructor
  let X : SchFT ℂ := ⟨U.toScheme,U.ι ≫ W.V.π⟩
  let i : X ⟶ W.V := ⟨U.ι,rfl⟩
  let r : X ⟶ P.T := ⟨v,by
    change v ≫ P.T.π = U.ι ≫ W.V.π
    rw [← P.v.over,← Category.assoc,sq.w,Category.assoc,W.cover.over]⟩
  obtain ⟨k,sk,hk⟩ := PartWindow.algebraize P W.cover ho hb τ Δ r i sq
  refine ⟨k.hom, MorphismProperty.of_isPullback (P := @IsFinite) sk inferInstance,
    MorphismProperty.of_isPullback (P := @Etale) sk inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) sk inferInstance,?_,?_⟩
  · intro T t x y hc
    obtain ⟨u,_,hy,hx⟩ := (M.partAction_graph e C W t _ _).mp hc
    exact PartWindow.invariant P W.cover ho τ Δ W.laws r i sq k sk hk u y x hy hx
  · rw [(M.partProjection_spec e C W).1]
    exact k.over

/-- The cover on the entire normalization is the original RET model on the
part and the identity on its complement. Only the domain of the invariant
map is shrunk. Both its images (in the part and in the smooth locus of the
original node) are recorded. -/
def PartPatch (Y : SchFT ℂ) : Prop :=
  ∃ (K : (N).Opens) (_ : (K : Set N) = (Set.range C.e.hom)ᶜ) (_ : M.action.Saturated K),
    let t := coprod.desc Q K.ι
    ∃ (_ : IsFinite t) (_ : Etale t) (_ : Surjective t)
      (B : AtlasAction D (t ≫ p ≫ a) (t ≫ p ≫ π)) (_ : B.Equivariant M.action t)
      (_ : (B₀).Equivariant B coprod.inl) (_ : IsPullback coprod.inr (𝟙 _) t K.ι)
      (L : (W.V.X ⨿ K.toScheme).Opens) (_ : B.Saturated L)
      (_ : (L : Set (W.V.X ⨿ K.toScheme : Scheme.{0})).Nonempty)
      (_ : Set.range (L.ι ≫ t) ⊆ Set.range C.e.hom)
      (_ : Set.range (L.ι ≫ t ≫ p) ⊆ (M.O : Set Z))
      (g : L.toScheme ⟶ Y.X) (_ : IsDominant g),
      g ≫ Y.π = (L.ι ≫ t ≫ p) ≫ π ∧ B.Invariant L g

/-- Intersect with the smooth isomorphism locus on the given model, then
transport the common open into the completed cover. -/
private theorem complete_part_window {X Y : SchFT ℂ} [Nonempty Y.X]
    {U : W.V.X.Opens} (hs : (B₀).Saturated U) (g : U.toScheme ⟶ X.X) [IsDominant g]
    (hi : (B₀).Invariant U g) (hg : g ≫ X.π = U.ι ≫ Q ≫ p ≫ π)
    (V : X.X.Opens) (j : V.toScheme ⟶ Y.X) [IsDominant j] (hj : j ≫ Y.π = V.ι ≫ X.π) :
    M.PartPatch e C W Y := by
  have hq : (B₀).Equivariant M.action Q := M.partAction_equivariant e C W
  obtain ⟨_,hf,he,hr⟩ := M.partProjection_spec e C W
  let R := Q ⁻¹ᵁ (p ⁻¹ᵁ M.O)
  have hR : (B₀).Saturated R := hq.saturated_preimage M.smooth_window.1
  have hd : Dense (R : Set W.V.X) := M.smooth_window.2.1.preimage (Q).isOpenMap
  obtain ⟨H',hH,hn,hle,k,hk,ho,hI⟩ :=
    (B₀).common_window R hR hd U hs g hi X.π hg V j Y.π hj
  obtain ⟨K,hK,hS,hF,hE,hT,B,hB,hj',hpb⟩ := hq.complete rfl
  let t := coprod.desc Q K.ι
  let m : W.V.X ⟶ W.V.X ⨿ K.toScheme := coprod.inl
  have mt : m ≫ t = Q := coprod.inl_desc ..
  have em : m ≫ t ≫ p ≫ π = Q ≫ p ≫ π := by rw [← Category.assoc,mt]
  obtain ⟨hsat,hdom,hinv,hov⟩ := hj'.open_image em hH hI ho
  have hK' : (K : Set N) = (Set.range C.e.hom)ᶜ :=
    hK.trans (congrArg (fun U : Set N => Uᶜ) hr)
  refine ⟨K,hK',hS,hF,hE,hT,B,hB,hj',hpb,m ''ᵁ H',hsat,hn.image m,?_,?_,_,hdom,?_,hinv⟩
  · change Set.range ((m ''ᵁ H').ι ≫ t) ⊆ _
    rw [← m.isoImage_inv_ι_assoc H',mt]
    rintro _ ⟨x,rfl⟩
    exact ⟨q (H'.ι ((m.isoImage H').inv x)),rfl⟩
  · change Set.range ((m ''ᵁ H').ι ≫ t ≫ p) ⊆ _
    rw [← m.isoImage_inv_ι_assoc H',← Category.assoc m t,mt]
    rintro _ ⟨x,rfl⟩
    exact hle ((m.isoImage H').inv x).property
  · simpa only [Category.assoc] using hov

private theorem complete_part_target {X : SchFT ℂ}
    (g : (q ⁻¹ᵁ P.v.hom.opensRange).toScheme ⟶ X.X) [IsDominant g]
    (hi : (B₀).Invariant (q ⁻¹ᵁ P.v.hom.opensRange) g)
    (hg : g ≫ X.π = (q ⁻¹ᵁ P.v.hom.opensRange).ι ≫ Q ≫ p ≫ π) :
    M.PartPatch e C W X := by
  obtain ⟨x⟩ := P.ne
  obtain ⟨y,hy⟩ := W.cover.hom.surjective (P.v.hom x)
  have : Nonempty X.X := ⟨g ⟨y,show q y ∈ Set.range P.v.hom from ⟨x,hy.symm⟩⟩⟩
  have : IsDominant (⊤ : X.X.Opens).ι := by
    constructor
    intro t
    exact subset_closure (show t ∈ Set.range (⊤ : X.X.Opens).ι from ⟨⟨t,trivial⟩,rfl⟩)
  exact M.complete_part_window e C W (X := X) (M.part_window_saturated e C W P)
    g hi hg ⊤ (⊤ : X.X.Opens).ι rfl

/-- Any finite quotient window gives a dominant invariant map on the completed
cover. No overlap assumption with the isomorphism locus is necessary. -/
theorem part_patch_coarse : M.PartPatch e C W P.O := by
  obtain ⟨g,_,_,hs,hi,hg⟩ := M.part_window_coarse e C W P
  exact M.complete_part_target e C W P g hi hg

/-- Target the given finite realization itself, without any positivity input. -/
theorem part_patch_of_comparison
    {B : Window C.complex.source C.complex.target P.T.ratPt P.O.ratPt}
    (ho : B.obj = P.v.pt) (hb : B.base = P.g.pt)
    {X : SchFT ℂ} (τ : X ⟶ P.O) [IsFinite τ.hom] [Etale τ.hom]
    (Δ : B.Comparison W.cover.pt W.act (τ.pt : X.ratPt → P.O.ratPt)) :
    M.PartPatch e C W X := by
  obtain ⟨g,_,_,hs,hi,hg⟩ := M.part_window_comparison e C W P ho hb τ Δ
  exact M.complete_part_target e C W P g hi hg

/-- Existence on a positive-dimensional smooth affine quotient, using only
the chosen part and its RET model. -/
theorem part_patch_of_model :
    ∃ P : FinitePatch C.complex, Set.range P.v.hom ⊆
      (C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z))) ∧ M.PartPatch e C W P.O := by
  obtain ⟨hl,ha,hn,hd,_⟩ := M.part_geometry e C
  obtain ⟨P',hP⟩ := FinitePatch.exists_in C.complex (M.part_base e C) hn C.saturatedConnected
    hd (C.e.hom ⁻¹ᵁ (p ⁻¹ᵁ M.O)) (M.part_smooth_window e C).2.1
  exact ⟨P',hP,M.part_patch_coarse e C W P'⟩

/-- A common open on just one sheet suffices. Dominance, invariance and
positive dimension are conclusions, not part of the comparison input. -/
theorem part_patch_of_sheet {B : Window C.complex.source C.complex.target P.T.ratPt P.O.ratPt}
    (ho : B.obj = P.v.pt) (hb : B.base = P.g.pt)
    {X : SchFT ℂ} (τ : X ⟶ P.O) [IsFinite τ.hom] [Etale τ.hom]
    (Δ : B.Comparison W.cover.pt W.act (τ.pt : X.ratPt → P.O.ratPt))
    (sheet : GeneralTypeSheet X) :
    ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProjective Y.π),
      0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧ M.PartPatch e C W Y := by
  obtain ⟨g,_,_,hs,hi,hg⟩ := M.part_window_comparison e C W P ho hb τ Δ
  obtain ⟨T,Y,hT,hsm,hY,hpr,v,w,hv,hw,hd,hbig⟩ := sheet
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  have : Etale (v ≫ τ).hom := inferInstanceAs (Etale (v.hom ≫ τ.hom))
  have hdim := (P.pos.trans_eq (Resolved.etale_dim (v ≫ τ)).symm).trans_eq (Resolved.etale_dim w)
  have : IsDominant w.hom := ⟨hd⟩
  let j := v.hom.isoOpensRange.inv ≫ w.hom
  have hj : IsDominant j := (IsDominant.comp_iff _ _).mpr inferInstance
  have eo : j ≫ Y.π = v.hom.opensRange.ι ≫ X.π := by
    unfold j
    rw [Category.assoc,w.over,← v.over,← Category.assoc,v.hom.isoOpensRange_inv_comp]
  exact ⟨Y,hsm,hY,hpr,hdim,hbig,M.complete_part_window e C W (X := X)
    (M.part_window_saturated e C W P) g hi hg v.hom.opensRange j eo⟩

section Frames
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SelectedFrame.Restriction.top
variable {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  {I : Model E₁} {G₁ H₁ : Type} [Group G₁] [Countable G₁] [MulAction G₁ (Flag I)]
  [AddCommGroup H₁] [Module ℝ H₁] [FiniteDimensional ℝ H₁] [DistribMulAction G₁ H₁]
  [SMulCommClass G₁ ℝ H₁] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {f₁ : C.complex.obj ⟶ J₀.obj} {F : SelectedFrame G₁ H₁ L f₁ P} (r : F.Restriction)

/-- For a realization of the restricted representation no finite comparison
is an input: use the given model's own sheet frame and the based frame. -/
theorem part_patch_of_realizes {ι : FiniteImage (F.C.loopGroup r.b)}
    (W' : C.complex.ActionModel F.C.Z.proj (retDeck F.C.Z) F.C.act r.b ι)
    {X : SchFT ℂ} {τ : X ⟶ P.O} (real : Realizes r.monodromy ι τ)
    (sheet : GeneralTypeSheet X) :
    ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProjective Y.π),
      0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧ M.PartPatch e C W' Y := by
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := F.B.locallyPathConnectedSpace
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  obtain ⟨hfin,het,_,hp,⟨bF⟩⟩ := real
  let Δ := r.comparison.finiteComparison F.C.deck F.C.equivariant F.C.covering F.C.laws
    r.hv r.chains W'.frame W'.covering W'.laws r.x bF
  exact M.part_patch_of_sheet e C W' P F.obj F.base τ Δ sheet

/-- Direct entry from the existing one-sheet hypothesis. RET supplies a
model on the part for precisely the finite quotient selected by that sheet. -/
theorem part_patch_of_hasSheet (good : r.HasSheet) :
    ∃ (ι : FiniteImage (F.C.loopGroup r.b))
      (W' : C.complex.ActionModel F.C.Z.proj (retDeck F.C.Z) F.C.act r.b ι)
      (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProjective Y.π),
      0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧ M.PartPatch e C W' Y := by
  obtain ⟨ι,X,τ,real,sheet⟩ := good
  obtain ⟨_,ha,hn,_,hs⟩ := M.part_geometry e C
  let : TopologicalSpace ι.carrier := ⊥
  let : DiscreteTopology ι.carrier := ⟨rfl⟩
  have hc : Continuous (fun z : {z : C.complex.arr.ratPt × F.C.Z.TotalSpace //
      F.C.Z.proj z.2 = C.complex.source z.1} => F.C.act z.val.1 z.val.2) :=
    F.C.laws.continuous.comp (continuous_subtype_val.subtype_mk (fun z => z.property.symm))
  obtain ⟨W'⟩ := C.complex.action_of_ret F.C.laws (F.C.deck.ret_model_of_image
    (src := C.complex.src) (tgt := C.complex.tgt) F.C.equivariant hn F.C.covering F.C.surj
    (fun t x h => F.C.laws.target t x h.symm) hc hs r.b ι)
  exact ⟨ι,W',M.part_patch_of_realizes e C P r W' real sheet⟩

end Frames

#print axioms PartWindow.algebraize
#print axioms PartWindow.invariant_of_sft
#print axioms PartWindow.invariant
#print axioms part_window_saturated
#print axioms part_window_pullback
#print axioms part_window_coarse
#print axioms part_window_comparison
#print axioms PartPatch
#print axioms complete_part_window
#print axioms complete_part_target
#print axioms part_patch_coarse
#print axioms part_patch_of_comparison
#print axioms part_patch_of_model
#print axioms part_patch_of_sheet
#print axioms part_patch_of_realizes
#print axioms part_patch_of_hasSheet

end NormalModification
end
end Positive.Whole

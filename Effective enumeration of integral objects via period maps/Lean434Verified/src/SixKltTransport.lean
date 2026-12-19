import SixKltLocalFixed

/-!
# §6.1. Transport of the entire germ obstruction to each branch

The image of the fibre fundamental group in the ambient smooth space is
already the image of every sufficiently small saturated neighbourhood.
This also identifies the permutations on the very same ambient germs.

On a single connected finite étale cover per resolution component all
these germs extend uniquely on the pointed components of small saturated
neighbourhoods. The fibre permutation group embeds in the deck stabilizer
of every normalization branch reached over the pointed component of the
fibre (every branch for a connected fibre). Only the embedding, not the
cover, depends on the branch.

On the original resolution we separate horizontal continuation from the
remaining finite obstruction. We do not assume that a klt point supplies
a particular chart on the normalization or a fundamental group comparison.
-/

noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Cover Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000

namespace Positive.TheoremSix.KltTransport
open KltTopology KltGerm KltPrime KltFixed KltLocalFixed
open private restrictFrame same_branch lift_normalization from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Frames
variable {Y A : SchFT ℂ} {o : Y.ratPt} {G : Type} [Group G]
  {σ : FundamentalGroup Y.ratPt o →* G} {Q : FiniteImage G}

/-- Keep just the component through the label `1`. Surjectivity is used here:
otherwise discarding other components could discard part of the frame. -/
private theorem connected_frame [Smooth Y.π] (sur : Function.Surjective σ) (Q : FiniteImage G) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y) (_ : IsFinite e.hom) (_ : Etale e.hom),
      ConnectedSpace A.X ∧ Nonempty (BasedFrame e.finCovering_pt.covering σ Q) := by
  obtain ⟨T,r,hf,he,_,⟨B⟩⟩ := smooth_based_frame σ Q
  have := ret_ratPt_locallyPathConnected Y
  have := ret_ratPt_locallyPathConnected T
  let C := connectedComponent (B.coord 1).val
  have hc : IsClopen C := isClopen_connectedComponent
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have mem (k : Q.carrier) : (B.coord k).val ∈ C := by
    rw [show C = _ from rfl, ← ConnectedComponents.coe_eq_coe', B.same_component_iff]
    exact (Q.onto.comp sur) _
  let f : C → Y.ratPt := r.pt ∘ Subtype.val
  have hf' : FinCovering f := r.finCovering_pt.comp (.subtype hc)
  let b : Q.carrier ≃ Pfiber f o := {
    toFun := fun k ↦ ⟨⟨(B.coord k).val,mem k⟩,(B.coord k).property⟩
    invFun := fun z ↦ B.coord.symm ⟨z.val.val,z.property⟩
    left_inv := fun k ↦ B.coord.symm_apply_apply k
    right_inv := fun z ↦ Subtype.ext (Subtype.ext (congrArg (fun t : Pfiber r.pt o ↦ t.val)
      (B.coord.apply_symm_apply ⟨z.val.val,z.property⟩))) }
  have step (γ : FundamentalGroup Y.ratPt o) (k : Q.carrier) :
      hf'.covering.monodromy γ.toPath (b k) = b (Q.map (σ γ) * k) := by
    have eq := Covering.map_fiberOver hf'.covering r.finCovering_pt.covering
      (continuous_subtype_val (p := fun x ↦ x ∈ C)) (fun _ ↦ rfl) γ.toPath (b k)
    exact Subtype.ext (Subtype.ext (congrArg (fun t : Pfiber r.pt o ↦ t.val)
      (eq.symm.trans (B.follow γ k))))
  obtain ⟨A,e,u,ef,ee,hu⟩ := smooth_finite_covering (O := Y) f hf'
  have : ConnectedSpace A.ratPt := Function.Surjective.connectedSpace u.surjective u.continuous
  have : PreconnectedSpace A.X := (A.π.denseRange_anSupport s₀).preconnectedSpace
    (A.π.anSupport s₀).continuous
  have : Nonempty A.X := ⟨(u (b 1).val).val.support⟩
  let E := Covering.isoFiberOver hf'.covering e.finCovering_pt.covering u hu
  refine ⟨A,e,ef,ee,⟨inferInstance⟩,⟨b.trans (E.e o),fun γ k ↦ ?_⟩⟩
  exact (E.commutes γ.toPath (b k)).trans (congrArg (E.e o) (step γ k))

variable (e : A ⟶ Y) [IsFinite e.hom] [Etale e.hom] [ConnectedSpace A.X]

/-- Algebraize the based lift. Left translations fixing one coordinate fix
all coordinates, so the same criterion works for every requested endpoint. -/
private theorem deck_at (B : BasedFrame e.finCovering_pt.covering σ Q)
    (z w : Pfiber e.pt o) :
    ∃ d : A ⟶ A, d ≫ e = e ∧ d.pt z.val = w.val := by
  have := ret_ratPt_connected A
  have := ret_ratPt_locallyPathConnected A
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A.ratPt)
  obtain ⟨z,hz⟩ := z
  change e.pt z = o at hz
  subst o
  let f : C(A.ratPt,Y.ratPt) := ⟨e.pt,e.continuous_pt s₀⟩
  have fixed (γ : FundamentalGroup A.ratPt z) :
      e.finCovering_pt.covering.monodromy (FundamentalGroup.map f z γ).toPath w = w := by
    let α := FundamentalGroup.map f z γ
    have st : α ∈ (Q.map.comp σ).ker := by
      rw [← B.branchProfile.stabilizer ⟨z,rfl⟩]
      exact e.finCovering_pt.covering.monodromy_map γ.toPath
    rw [← B.branchProfile.kernel] at st
    exact DFunLike.congr_fun (show e.finCovering_pt.covering.monodromyPerm (e.pt z) α = 1 from st) w
  obtain ⟨F,hF,hf⟩ := (Active.fixed_iff_based_lift e.finCovering_pt.covering f (t := z) w).mp fixed
  obtain ⟨d,de,hd⟩ := ret_full e e F F.continuous (fun z ↦ (hf z).symm)
  exact ⟨d,de,(hd z).trans hF⟩

/-- A connected framed scheme carries the opposite regular action by
*scheme morphisms*. The inverse makes this a homomorphism into `End`. -/
private theorem deck_action (B : BasedFrame e.finCovering_pt.covering σ Q)
    (sur : Function.Surjective σ) :
    ∃ D : Q.carrier →* End A.X, Function.Injective D ∧ (∀ g, D g ≫ e.hom = e.hom) ∧
      ∀ g k, (D g).pt (B.coord k).val.val = (B.coord (k * g⁻¹)).val.val := by
  choose d de hd using fun g : Q.carrier ↦ deck_at e B (B.coord 1) (B.coord g⁻¹)
  have transport (g k : Q.carrier) : (d g).pt (B.coord k).val = (B.coord (k * g⁻¹)).val := by
    obtain ⟨γ,hγ⟩ := (Q.onto.comp sur) k
    change Q.map (σ γ) = k at hγ
    have comm (z : A.ratPt) : e.pt ((d g).pt z) = e.pt z := by rw [← SFT.pt_comp,de]
    let u := Covering.fiberOver comm o
    have nat : e.finCovering_pt.covering.monodromyPerm o γ (u (B.coord 1)) =
        u (e.finCovering_pt.covering.monodromyPerm o γ (B.coord 1)) :=
      Covering.map_fiberOver e.finCovering_pt.covering e.finCovering_pt.covering
        ((d g).continuous_pt s₀) comm γ.toPath (B.coord 1)
    rw [show u (B.coord 1) = B.coord g⁻¹ from Subtype.ext (hd g), B.follow, B.follow,
      hγ,mul_one] at nat
    exact congrArg Subtype.val nat.symm
  have := ret_ratPt_connected A
  have ext (v w : A ⟶ A) (vw : v ≫ e = w ≫ e) (eq : v.pt (B.coord 1).val = w.pt (B.coord 1).val) :
      v = w := by
    have comp : e.pt ∘ v.pt = e.pt ∘ (w.pt : A.ratPt → A.ratPt) := by
      funext a
      simp only [Function.comp_apply,← SFT.pt_comp,vw]
    exact ret_faithful e v w vw (congrFun (e.finCovering_pt.covering.eq_of_comp_eq
      (v.continuous_pt s₀) (w.continuous_pt s₀) comp _ eq))
  let D : Q.carrier →* End A.X := {
    toFun := fun g ↦ (d g).hom
    map_one' := by
      have eq : d 1 = 𝟙 A := ext _ _ ((de 1).trans (Category.id_comp e).symm) (by
        rw [hd,inv_one]; rfl)
      rw [eq]; rfl
    map_mul' := by
      intro g k
      have eq : d (g*k) = d k ≫ d g := ext _ _ (by rw [Category.assoc,de,de,de]) (by
        rw [SFT.pt_comp,hd,hd,transport,mul_inv_rev])
      rw [eq]; rfl }
  refine ⟨D,?_,fun g ↦ congrArg SFT.Hom.hom (de g),fun g k ↦ congrArg Subtype.val (transport g k)⟩
  intro g k eq
  have h : d g = d k := SFT.Hom.ext eq
  apply inv_injective
  apply B.coord.injective
  exact Subtype.ext (by rw [← hd,← hd,h])

end Frames

open private locallyPathConnected_total from PathStabilizer
section Transport

/-- Restrict the finite quotient to a finite local image. We need the map,
not just equality of the orders of two images. -/
private theorem embed_image {L P G : Type} [Group L] [Group P] [Group G]
    (μ : P →* G) (u : L →* P) [Finite (μ.comp u).range]
    (q : FiniteImage μ.range) (hq : TorsionFreeKernel q) :
    ∃ ρ : (μ.comp u).range →* q.carrier, Function.Injective ρ ∧
      ρ.range = (q.map.comp (μ.rangeRestrict.comp u)).range := by
  have le : (μ.comp u).range ≤ μ.range := by
    rintro _ ⟨l,rfl⟩
    exact ⟨u l,rfl⟩
  let r := Subgroup.inclusion le
  refine ⟨q.map.comp r,(injective_iff_map_eq_one _).mpr ?_,?_⟩
  · intro g eq
    apply Subgroup.inclusion_injective le
    rw [map_one]
    apply hq (r g) eq
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g,orderOf_pos g,by
      rw [← map_pow,pow_orderOf_eq_one,map_one]⟩
  · ext g
    constructor
    · rintro ⟨⟨_,l,rfl⟩,rfl⟩
      exact ⟨l,rfl⟩
    · rintro ⟨l,rfl⟩
      exact ⟨(μ.comp u).rangeRestrict l,rfl⟩

variable {Y A : SchFT ℂ} {S : Set Y.ratPt} [LocallyPathConnectedSpace S]
    {a : S} {G H : Type} [Group G] [Group H]
    {σ : FundamentalGroup Y.ratPt a.val →* G} {q : FiniteImage G}
    (e : A ⟶ Y) [IsFinite e.hom] [Etale e.hom] [ConnectedSpace A.X]

/-- At a prescribed label `k` conjugate the subgroup by `k⁻¹` before using
right translations. Its orbit is exactly the part of the sheet fibre in
the chosen component, including when the subgroup is not normal. -/
private theorem at_label (B : BasedFrame e.finCovering_pt.covering σ q)
    (sur : Function.Surjective σ) (ρ : H →* q.carrier) (inj : Function.Injective ρ)
    (im : ρ.range = (q.map.comp (σ.comp (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a))).range) (k : q.carrier) :
    let b := restrictFrame a B
    ∃ D : H →* End A.X, Function.Injective D ∧ (∀ g, D g ≫ e.hom = e.hom) ∧
      (∀ g, ∃ w : Pfiber (S.restrictPreimage e.pt) a, Joined (b.coord k).val w.val ∧
        (D g).pt (B.coord k).val.val = w.val.val.val) ∧
      ∀ w : Pfiber (S.restrictPreimage e.pt) a, Joined (b.coord k).val w.val →
        ∃ g, (D g).pt (B.coord k).val.val = w.val.val.val := by
  intro b
  have := locallyPathConnected_total (e.finCovering_pt.covering.restrictPreimage S)
  obtain ⟨d,hi,de,act⟩ := deck_action e B sur
  let c := MulAut.conj k⁻¹
  let D := d.comp (c.toMonoidHom.comp ρ)
  have move (g : H) : (D g).pt (B.coord k).val.val = (B.coord (ρ g⁻¹ * k)).val.val := by
    change (d (c (ρ g))).pt _ = _
    rw [act,map_inv,← map_inv,show c = _ from rfl,MulAut.conj_apply,inv_inv,
      ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have same (l : q.carrier) : Joined (b.coord k).val (b.coord l).val ↔ l * k⁻¹ ∈ ρ.range := by
    rw [im,← b.same_component_iff,ConnectedComponents.coe_eq_coe,connectedComponent_eq_iff_joined]
    exact ⟨Joined.symm,Joined.symm⟩
  refine ⟨D,hi.comp (c.injective.comp inj),fun g ↦ de _,fun g ↦ ?_,?_⟩
  · refine ⟨b.coord (ρ g⁻¹ * k),(same _).mpr ?_,move g⟩
    rw [mul_inv_cancel_right]
    exact ⟨_,rfl⟩
  · intro w hw
    obtain ⟨l,rfl⟩ := b.coord.surjective w
    obtain ⟨g,hg⟩ := (same l).mp hw
    refine ⟨g⁻¹,?_⟩
    rw [move,inv_inv,hg,inv_mul_cancel_right]
    rfl

end Transport

section Rebase

/-- Transporting the base point preserves the full image up to isomorphism.
This is for the given, possibly infinite covering, before finite reduction. -/
private theorem path_image {T E Y : Type} [TopologicalSpace T] [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (hp : IsCoveringMap p) (j : C(T,Y))
    (a : T) {o : Y} (r : Path o (j a)) :
    let b := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.toMonoidHom
    let u := (hp.monodromyPerm (j a)).comp (FundamentalGroup.map j a)
    let v := (hp.monodromyPerm o).comp (b.comp (FundamentalGroup.map j a))
    u.ker = v.ker ∧ Nonempty (u.range ≃* v.range) := by
  intro b
  let u := (hp.monodromyPerm (j a)).comp (FundamentalGroup.map j a)
  let v := (hp.monodromyPerm o).comp (b.comp (FundamentalGroup.map j a))
  let R := Path.Homotopic.Quotient.mk r
  have comm (γ : FundamentalGroup T a) (z : Pfiber p o) :
      hp.monodromy R (v γ z) = u γ (hp.monodromy R z) := by
    change hp.monodromy R (hp.monodromy (R.trans ((γ.toPath.map j).trans R.symm)) z) =
      hp.monodromy (γ.toPath.map j) (hp.monodromy R z)
    rw [hp.monodromy_trans_apply R, hp.monodromy_trans_apply (γ.toPath.map j),
      ← hp.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,hp.monodromy_refl]
    rfl
  have ker : u.ker = v.ker := by
    ext γ
    change u γ = 1 ↔ v γ = 1
    constructor
    · intro h
      apply Equiv.ext
      intro z
      apply (hp.monodromy_bijective R).injective
      rw [comm,h]; rfl
    · intro h
      apply Equiv.ext
      intro w
      obtain ⟨z,rfl⟩ := (hp.monodromy_bijective R).surjective w
      rw [← comm,h]; rfl
  let eq := QuotientGroup.quotientMulEquivOfEq ker
  exact ⟨ker,⟨(QuotientGroup.quotientKerEquivRange u).symm.trans
    (eq.trans (QuotientGroup.quotientKerEquivRange v))⟩⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {Y : SchFT ℂ} {F : Y.ratPt → Set (Fil V)}

/-- On *any* subspace with finite germ image the closed-lift criterion
for this one finite cover is exact, not just a divisibility of degrees. -/
private theorem detects {A : SchFT ℂ} (e : A ⟶ Y) [IsFinite e.hom] [Etale e.hom]
    (h : LocalLifts M F) (o : Y.ratPt)
    (q : FiniteImage (h.covering.monodromyPerm o).range) (hq : TorsionFreeKernel q)
    (B : BasedFrame e.finCovering_pt.covering (h.covering.monodromyPerm o).rangeRestrict q)
    (S : Set Y.ratPt) (a : S) (r : Path o a.val)
    (fin : Finite (mon h (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a).range)
    (z : Pfiber e.pt a.val) (γ : FundamentalGroup S a) :
    let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
    e.finCovering_pt.covering.monodromy (γ.toPath.map j) z = z ↔ mon h j a γ = 1 := by
  intro j
  let μ := h.covering.monodromyPerm o
  let b := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.toMonoidHom
  let f := b.comp (FundamentalGroup.map j a)
  obtain ⟨ker,⟨α⟩⟩ := path_image h.covering j a r
  have : Finite ((h.covering.monodromyPerm (j a)).comp (FundamentalGroup.map j a)).range := fin
  have : Finite (μ.comp f).range := Finite.of_surjective α α.surjective
  have iff : mon h j a γ = 1 ↔ μ (f γ) = 1 :=
    SetLike.ext_iff.mp ker γ
  rw [iff]
  let B' := B.rebase r
  have st : e.finCovering_pt.covering.monodromy (γ.toPath.map j) z = z ↔
      q.map (μ.rangeRestrict (f γ)) = 1 :=
    SetLike.ext_iff.mp (B'.branchProfile.stabilizer z) (FundamentalGroup.map j a γ)
  rw [st]
  constructor
  · intro eq
    have tors : IsOfFinOrder (μ.rangeRestrict (f γ)) := by
      obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite ((μ.comp f).rangeRestrict γ))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext
        (congrArg (fun t : (μ.comp f).range ↦ t.val) en)⟩
    exact congrArg (fun t : μ.range ↦ t.val) (hq _ eq tors)
  · intro eq
    rw [show μ.rangeRestrict (f γ) = 1 from Subtype.ext eq,map_one]

/-- One connected finite étale map per ambient component. At any sheet
above a constant-period subspace the local permutation group acts by
algebraic deck transformations of the *ambient* map. Its orbit consists
of exactly those sheets joined to that sheet over the subspace. -/
theorem simultaneous_detector [Smooth Y.π] (h : LocalLifts M F) (o : Y.ratPt) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y) (_ : IsFinite e.hom) (_ : Etale e.hom), ConnectedSpace A.X ∧
      (∃ z : A.ratPt, e.pt z = o) ∧
      (∀ (S : Set Y.ratPt) (a : S), Joined o a.val →
        let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
        Finite (mon h j a).range → ∀ (z : Pfiber e.pt a.val) (γ : FundamentalGroup S a),
          e.finCovering_pt.covering.monodromy (γ.toPath.map j) z = z ↔ mon h j a γ = 1) ∧
      ∀ (S : Set Y.ratPt) [LocallyPathConnectedSpace S]
        (a : S), Joined o a.val → (∀ u v : S, F u.val = F v.val) →
        ∀ v : Pfiber (S.restrictPreimage e.pt) a,
          ∃ D : (mon h (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y.ratPt)) a).range →* End A.X,
            Function.Injective D ∧ (∀ g, D g ≫ e.hom = e.hom) ∧
            (∀ g, ∃ w : Pfiber (S.restrictPreimage e.pt) a, Joined v.val w.val ∧
              (D g).pt v.val.val.val = w.val.val.val) ∧
            ∀ w : Pfiber (S.restrictPreimage e.pt) a, Joined v.val w.val →
              ∃ g, (D g).pt v.val.val.val = w.val.val.val := by
  let μ := h.covering.monodromyPerm o
  obtain ⟨q,hq⟩ := finite_detector h o
  obtain ⟨A,e,hf,he,hc,⟨B⟩⟩ := connected_frame (Y := Y) μ.rangeRestrict_surjective q
  refine ⟨A,e,hf,he,hc,⟨_,(B.coord 1).property⟩,
    fun S a r ↦ detects e h o q hq B S a r.somePath,?_⟩
  intro S _ a path constant v
  let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : Path o (j a) := path.somePath
  let b := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
  let f := b.toMonoidHom.comp (FundamentalGroup.map j a)
  obtain ⟨_,⟨α⟩⟩ := path_image h.covering j a r
  have : Finite ((h.covering.monodromyPerm (j a)).comp (FundamentalGroup.map j a)).range :=
    finite_mon h j constant a
  have : Finite (μ.comp f).range := Finite.of_surjective α α.surjective
  obtain ⟨ρ,inj,im⟩ := embed_image μ f q hq
  let ρ' := ρ.comp α.toMonoidHom
  have eq : ρ'.range = ρ.range := by
    ext g
    exact ⟨fun ⟨u,hu⟩ ↦ ⟨α u,hu⟩,fun ⟨v,hv⟩ ↦ ⟨α.symm v,by
      change ρ (α (α.symm v)) = g; rw [α.apply_symm_apply,hv]⟩⟩
  let B' := B.rebase r
  obtain ⟨k,rfl⟩ := (restrictFrame a B').coord.surjective v
  exact at_label e B' (μ.rangeRestrict_surjective.comp b.surjective) ρ' (inj.comp α.injective)
    (eq.trans im) k

end Rebase

section Neighbourhoods

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]

/-- Image in the ambient fundamental group, not the intrinsic group of `S`. -/
abbrev loopImage (S : Set Y) (a : S) :=
  (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y)) a).range

private theorem loopImage_mono {S T : Set Y} (hst : S ⊆ T) (a : S) :
    loopImage S a ≤ loopImage T (Set.inclusion hst a) := by
  let k : C(S,T) := ⟨Set.inclusion hst,continuous_inclusion hst⟩
  let j : C(T,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  rintro _ ⟨γ,rfl⟩
  exact ⟨FundamentalGroup.map k a γ,
    (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := k) (g := j)).symm⟩

/-- Use the coset action, not a quotient *group*: there is no reason for a
fibre subgroup to be normal. The extra fixed sheet supplies a section on
components not meeting the chosen point. -/
private theorem coset_cover [StronglyLocallyContractibleSpace Y] {o : Y}
    (H : Subgroup (FundamentalGroup Y o)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (q : E → Y) (hq : IsCoveringMap q)
      (z : Pfiber q o), (∀ γ : FundamentalGroup Y o, hq.monodromy γ.toPath z = z ↔ γ ∈ H) ∧
        ∃ s : C(Y,E), ∀ y, q (s y) = y := by
  let G := FundamentalGroup Y o
  let ρ : G →* Equiv.Perm (Option (G ⧸ H)) := {
    toFun := fun g ↦ (MulAction.toPermHom G (G ⧸ H) g).optionCongr
    map_one' := by rw [map_one]; apply Equiv.ext; intro a; cases a <;> rfl
    map_mul' := by intro g h; rw [map_mul]; apply Equiv.ext; intro a; cases a <;> rfl }
  obtain ⟨E,τ,q,hq,⟨u⟩⟩ := (PathAction.ofLoops ρ).exists_covering
  let w := some (QuotientGroup.mk (s := H) 1)
  refine ⟨E,τ,q,hq,u.e o w,?_,?_⟩
  · intro γ
    have e := u.commutes γ.toPath w
    rw [PathAction.ofLoops_loop] at e
    rw [← Covering.act, e, (u.e o).injective.eq_iff]
    change some (QuotientGroup.mk (s := H) (γ * 1)) = some (QuotientGroup.mk (s := H) 1) ↔ _
    rw [Option.some.injEq, QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]
  · let s := fun y ↦ (u.e y none).val
    have es : ∀ y, q (s y) = y := fun y ↦ (u.e y none).property
    refine ⟨⟨s,?_⟩,es⟩
    apply (Covering.continuous_lift_iff hq (ContinuousMap.id Y) s es).mpr
    intro x y γ
    have e := u.commutes γ none
    have fix : (PathAction.ofLoops ρ).act γ none = none := by
      unfold PathAction.ofLoops
      dsimp only
      split <;> rfl
    rw [fix] at e
    have hid : γ.map (ContinuousMap.id Y) = γ := by
      induction γ using Quotient.inductionOn with
      | _ δ => rfl
    rw [hid]
    exact e

/-- A prescribed sheet fixed by the fibre group extends across the fibre,
including the case when it is disconnected. -/
private theorem extend_at_component {S : Set Y} [LocallyPathConnectedSpace S] (a : S)
    {E : Type} [TopologicalSpace E] {q : E → Y} (hq : IsCoveringMap q) (z : Pfiber q a.val)
    (fix : ∀ γ : FundamentalGroup Y a.val, hq.monodromy γ.toPath z = z ↔ γ ∈ loopImage S a)
    (s : C(Y,E)) (es : ∀ y, q (s y) = y) :
    ∃ t : C(S,E), t a = z.val ∧ ∀ y, q (t y) = y.val := by
  classical
  let C := connectedComponent a
  have ho : IsOpen C := isOpen_connectedComponent
  have hc : IsClosed C := isClosed_connectedComponent
  have := ho.locallyPathConnectedSpace
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := C)
  let b : C := ⟨a,mem_connectedComponent⟩
  let k : C(C,S) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(S,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨g,gb,eg⟩ := (Active.fixed_iff_based_lift hq (j.comp k) (t := b) z).mp
    (fun γ ↦ (fix _).mpr ⟨FundamentalGroup.map k b γ,
      (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := k) (g := j)).symm⟩)
  let t := fun y : S ↦ if hy : y ∈ C then g ⟨y,hy⟩ else s y.val
  have onC (v : C) : t v.val = g v := dite_eq_left v.property
  have ct : ContinuousOn t C := continuousOn_iff_continuous_domRestrict.mpr
    (g.continuous.congr (fun v ↦ (onC v).symm))
  have ct' : ContinuousOn t Cᶜ := (s.continuous.comp continuous_subtype_val).continuousOn.congr
    (fun _ hy ↦ dite_eq_right hy)
  refine ⟨⟨t,continuous_iff_continuousAt.mpr (fun y ↦ ?_)⟩,(onC b).trans gb,fun y ↦ ?_⟩
  · by_cases hy : y ∈ C
    · exact ho.continuousOn_iff.mp ct hy
    · exact hc.isOpen_compl.continuousOn_iff.mp ct' hy
  · change q (t y) = _
    unfold t
    split
    · exact eg _
    · exact es _

/-- Stabilization on *all* sufficiently small saturated neighbourhoods.
This compares subgroups in the smooth ambient space, including nonnormal,
nontrivial and infinite subgroups. Neither connected fibres nor local
contractibility of the singular base are required. -/
theorem stable_loopImage [T2Space Y] [StronglyLocallyContractibleSpace Y]
    {f : Y → X} (hf : IsProperMap f) (x : X) [LocallyPathConnectedSpace ↥(f ⁻¹' {x})]
    (a : ↥(f ⁻¹' {x})) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ V ⊆ U, ∀ hx : x ∈ V,
      loopImage (f ⁻¹' V) ⟨a.val,preimage_mono (singleton_subset_iff.mpr hx) a.property⟩ =
        loopImage (f ⁻¹' {x}) a := by
  let S := f ⁻¹' {x}
  obtain ⟨E,τ,q,hq,z,fix,s,es⟩ := coset_cover (loopImage S a)
  obtain ⟨A,ha,eA⟩ := extend_at_component a hq z fix s es
  obtain ⟨W,hw,sub,t,ct,et,ht⟩ := extend_section hq.isLocalHomeomorph
    (hf.isCompact_preimage isCompact_singleton) ⟨a.val,a.property⟩ A eA
  obtain ⟨U,hu,hx,hU⟩ := shrink_under_closed_map hf.isClosedMap hw sub
  refine ⟨U,hu,hx,fun V hv h ↦ le_antisymm ?_ (loopImage_mono (preimage_mono
    (singleton_subset_iff.mpr h)) a)⟩
  let T := f ⁻¹' V
  let b : T := ⟨a.val,preimage_mono (singleton_subset_iff.mpr h) a.property⟩
  let j : C(T,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have mem (y : T) : j y ∈ W := hU (hv y.property)
  rintro _ ⟨γ,rfl⟩
  apply (fix _).mp
  have eq := Covering.monodromy_lift hq j (t ∘ j) (ct.comp_continuous j.continuous mem)
    (fun y ↦ et _ (mem y)) γ.toPath
  have at_b : (⟨t (j b),et _ (mem b)⟩ : Pfiber q a.val) = z := Subtype.ext ((ht a).trans ha)
  rw [← at_b]
  exact eq

section Lifts
variable {A E : Type} [TopologicalSpace A] [TopologicalSpace E]

/-- Every initial point in the given covering extends uniquely over `T`
after pullback along `r`. Specifying its value is essential for uniqueness. -/
def ExtendsOn (q : E → Y) (r : A → Y) (T : Set A) (z : A) : Prop :=
  ∃ hz : z ∈ T, ∀ d : Pfiber q (r z), ∃! L : C(T,E),
    L ⟨z,hz⟩ = d.val ∧ ∀ u : T, q (L u) = r u.val

/-- All germs extend simultaneously on the component through `z` of the
inverse image of each sufficiently small open neighbourhood in the base. -/
def ComponentSections (q : E → Y) (f : Y → X) (r : A → Y) : Prop :=
  ∀ z : A, ∃ U : Set X, IsOpen U ∧ f (r z) ∈ U ∧ ∀ W ⊆ U, IsOpen W → f (r z) ∈ W →
    ExtendsOn q r (connectedComponentIn ((f ∘ r) ⁻¹' W) z) z

private theorem along_component [LocallyPathConnectedSpace A] {q : E → Y}
    (hq : IsCoveringMap q) {r : A → Y} (hr : Continuous r)
    {S : Set Y} (hs : IsOpen S) (z : A) (hz : r z ∈ S)
    (test : ∀ (γ : FundamentalGroup S ⟨r z,hz⟩) (δ : FundamentalGroup A z),
      γ.toPath.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y)) =
        δ.toPath.map (⟨r,hr⟩ : C(A,Y)) →
      hq.monodromyPerm (r z) (FundamentalGroup.map
        (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y)) ⟨r z,hz⟩ γ) = 1) :
    ExtendsOn q r (connectedComponentIn (r ⁻¹' S) z) z := by
  let T := connectedComponentIn (r ⁻¹' S) z
  have ht : IsOpen T := (hs.preimage hr).connectedComponentIn
  have zt : z ∈ T := mem_connectedComponentIn hz
  have sub : T ⊆ r ⁻¹' S := connectedComponentIn_subset _ _
  have hc : _root_.IsConnected T := ⟨⟨z,zt⟩,isPreconnected_connectedComponentIn⟩
  have := ht.locallyPathConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.mp (ht.isConnected_iff_isPathConnected.mp hc)
  let t : T := ⟨z,zt⟩
  let i : C(T,A) := ⟨Subtype.val,continuous_subtype_val⟩
  let j : C(S,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let v : C(A,Y) := ⟨r,hr⟩
  let k : C(T,S) := ⟨fun w ↦ ⟨r w.val,sub w.property⟩,(hr.comp i.continuous).subtype_mk _⟩
  refine ⟨zt,fun d ↦ ?_⟩
  have fixed (γ : FundamentalGroup T t) :
      hq.monodromy (FundamentalGroup.map (j.comp k) t γ).toPath d = d := by
    have eq := test (FundamentalGroup.map k t γ) (FundamentalGroup.map i t γ)
      ((Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := k) (g := j)).symm.trans
        (Path.Homotopic.Quotient.map_comp (p := γ.toPath) (f := i) (g := v)))
    change hq.monodromy (γ.toPath.map (j.comp k)) d = d
    rw [Path.Homotopic.Quotient.map_comp]
    exact DFunLike.congr_fun eq d
  obtain ⟨L,lt,el⟩ := (Active.fixed_iff_based_lift hq (j.comp k) (t := t) d).mp fixed
  refine ⟨L,⟨lt,el⟩,?_⟩
  rintro L' ⟨lt',el'⟩
  exact DFunLike.ext' (hq.eq_of_comp_eq L'.continuous L.continuous
    (funext fun y ↦ (el' y).trans (el y).symm) t (lt'.trans lt.symm))

end Lifts

end Neighbourhoods

section GermComparison

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ}
    {i : I ⟶ X} {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- The image of the whole permutation representation on ambient lift germs.
The ambient sheets at the base point do not depend on the subspace. -/
abbrev germImage {R : Scheme.{0}} {ρ : R ⟶ Sp ℂ} {F : ρ.An s₀ → Set (Fil V)}
    (h : LocalLifts M F) (S : Set (ρ.An s₀)) (a : S) :=
  (mon h (⟨Subtype.val,continuous_subtype_val⟩ : C(S,ρ.An s₀)) a).range

/-- On the actual resolution the full germ image stabilizes, as a subgroup
of the permutations of the *same sheets*. In particular it is finite even
on the saturated neighbourhood, where the period need not be constant. -/
theorem stable_germImage (hp : P.Resolves i π p)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀)
    (a : ↥(p.an hp.over ⁻¹' {x})) :
    let f := p.an hp.over (s := s₀)
    ∃ U : Set (π.An s₀), IsOpen U ∧ x ∈ U ∧ ∀ W ⊆ U, ∀ hx : x ∈ W,
      let b : ↥(f ⁻¹' W) := ⟨a.val,preimage_mono (singleton_subset_iff.mpr hx) a.property⟩
      germImage h (f ⁻¹' W) b = germImage h (f ⁻¹' {x}) a ∧
        Finite (germImage h (f ⁻¹' W) b) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  have : StronglyLocallyContractibleSpace (P.π.An s₀) := CManifold.slc Y.ratPt
  have := resolution_fibre_lpc p hp.over x
  intro f
  let S := f ⁻¹' {x}
  let j : C(S,P.π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  have constF (v w : S) : period (f v.val) = period (f w.val) :=
    congrArg period ((show f v.val = x from v.property).trans
      (show f w.val = x from w.property).symm)
  obtain ⟨U,hu,hx,eq⟩ := stable_loopImage (p.isProperMap_an (s := s₀) hp.over) x a
  refine ⟨U,hu,hx,?_⟩
  intro W hw hxw b
  have same : germImage h (f ⁻¹' W) b = germImage h S a := by
    unfold germImage mon
    rw [MonoidHom.range_comp,MonoidHom.range_comp]
    exact congrArg (Subgroup.map (h.covering.monodromyPerm a.val)) (eq W hw hxw)
  exact ⟨same,same.symm ▸ finite_mon h j constF a⟩

end GermComparison

section Resolution
open private fibreEquiv normalization_generic ramified_fixed from SixKltGerm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- Preservation at one lift is preservation of the entire branch. This is
functoriality of relative normalization, not connectedness of its fibres. -/
private theorem preserve {A : Scheme.{0}} (g : A ⟶ X) [IsProper g]
    (d : End A) (dg : d ≫ g = g) (z : A.pt ℂ) (t : g.normalization.pt ℂ)
    (hz : g.toNormalization.pt z = t) (hd : g.toNormalization.pt (d.pt z) = t) :
    ∀ w : A.pt ℂ, g.toNormalization.pt w = t → g.toNormalization.pt (d.pt w) = t := by
  let u := g.toNormalization
  have comm : g = (d ≫ u) ≫ g.fromNormalization := by
    rw [Category.assoc,g.toNormalization_fromNormalization,dg]
  let D := g.normalizationDesc _ _ comm
  have sq : u ≫ D = d ≫ u := g.toNormalization_normalizationDesc ..
  intro w hw
  change u.pt (d.pt w) = t
  rw [← Scheme.pt.pt_comp,← sq,Scheme.pt.pt_comp,hw,← hz,← Scheme.pt.pt_comp,sq,
    Scheme.pt.pt_comp]
  exact hd.trans hz.symm

omit [IsOpenImmersion i] in
/-- On the resolution component of `o`, **one** connected finite étale map
gives single-valued continuation over the components of small saturated
neighbourhoods, even for disconnected fibres. The full germ image embeds
into the deck maps preserving the whole inverse image of any normalization
branch reached above the base point (every branch for a connected fibre).
No fundamental group comparison, singularity test, or fixed point is assumed. -/
theorem branch_transport (hp : P.Resolves i π p)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (w : e ≫ P.π = A.π) (_ : IsFinite e),
      Etale e ∧ ConnectedSpace A.X ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ComponentSections (Point.base : FlagGerm M (period ∘ p.an hp.over) → P.π.An s₀)
        (p.an hp.over) (e.an w) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (t : (e ≫ p).fromNormalization.An x.val),
        (_root_.IsConnected (p.an hp.over ⁻¹' {x}) ∨
          ∃ b : (e ≫ p).An x.val, (e ≫ p).toNormalization.pt b.val = t.val ∧ e.pt b.val = a.val.val) →
          ∃ D : germImage h (p.an hp.over ⁻¹' {x}) a →* End A.X,
            Function.Injective D ∧ (∀ g, D g ≫ e = e) ∧
            ∀ g (z : A.X.pt ℂ), (e ≫ p).toNormalization.pt z = t.val →
              (e ≫ p).toNormalization.pt ((D g).pt z) = t.val := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  obtain ⟨A,e,hf,he,ca,⟨z₀,ez₀⟩,test,act⟩ := simultaneous_detector (Y := Y)
    (F := period ∘ p.an hp.over) h o
  have := ret_ratPt_connected A
  have := ret_ratPt_locallyPathConnected A
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A.ratPt)
  have path (z : A.ratPt) : Joined o (e.pt z) := by
    rw [← ez₀]
    exact (PathConnectedSpace.joined z₀ z).map (e.continuous_pt s₀)
  refine ⟨A,e.hom,e.over,hf,he,ca,?_,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨z⟩
      let v : A.ratPt := ⟨z.val,by rw [← e.over,Scheme.pt.pt_comp,z.property]; exact y.property⟩
      exact (show e.pt v = y from Subtype.ext z.property) ▸ path v
    · rintro ⟨γ⟩
      let v := e.finCovering_pt.covering.monodromy (.mk γ) ⟨z₀,ez₀⟩
      exact ⟨⟨v.val.val,congrArg Subtype.val (show e.pt v.val = y from v.property)⟩⟩
  · intro z
    let f := p.an hp.over (s := s₀)
    let x := f (e.pt z)
    let a : ↥(f ⁻¹' {x}) := ⟨e.pt z,rfl⟩
    obtain ⟨U,hu,hx,stable⟩ := stable_germImage hp h x a
    refine ⟨U,hu,hx,?_⟩
    intro W hw ho hW
    let S := f ⁻¹' W
    let b : S := ⟨e.pt z,hW⟩
    have fin := (stable W hw hW).2
    apply along_component h.covering (e.continuous_pt s₀)
      (ho.preimage (p.continuous_an hp.over)) z hW
    intro γ δ eq
    apply (test S b (path z) fin ⟨z,rfl⟩ γ).mp
    rw [eq]
    exact e.finCovering_pt.covering.monodromy_map δ.toPath
  intro x a t reach
  let S := p.an hp.over ⁻¹' {x}
  let g := e.hom ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have ge : g ≫ π = A.π := by unfold g; rw [Category.assoc,hp.over]; exact e.over
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  obtain ⟨z,hb,v,zv⟩ : ∃ z : ↥(e.pt ⁻¹' S), u.pt z.val.val = t.val ∧
      ∃ v : Pfiber (S.restrictPreimage e.pt) a, Joined z v.val := by
    rcases reach with hc|⟨b,hb,eb⟩
    · have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
      obtain ⟨b,hb⟩ := lift_normalization g x.val t
      let z : ↥(e.pt ⁻¹' S) := (fibreEquiv g ge x).symm b
      let L := e.finCovering_pt.covering.restrictPreimage S
      have := locallyPathConnected_total L
      obtain ⟨v,hv⟩ := component_onto L a (ConnectedComponents.mk z)
      exact ⟨z,hb,v,((connectedComponent_eq_iff_joined _ _).mp
        (ConnectedComponents.coe_eq_coe.mp hv)).symm⟩
    · let z : ↥(e.pt ⁻¹' S) := (fibreEquiv g ge x).symm b
      exact ⟨z,hb,⟨z,Subtype.ext (Subtype.ext eb)⟩,Joined.refl z⟩
  have oa : Joined o a.val := by
    rw [← show e.pt v.val.val = a.val from congrArg Subtype.val
      (show S.restrictPreimage e.pt v.val = a from v.property)]
    exact path _
  have constF (v w : S) : period (p.an hp.over v.val) = period (p.an hp.over w.val) :=
    congrArg period ((show p.an hp.over v.val = x from v.property).trans
      (show p.an hp.over w.val = x from w.property).symm)
  obtain ⟨D,inj,de,move,_⟩ := act S a oa constF v
  have branch (w : ↥(e.pt ⁻¹' S)) (zw : Joined z w) : u.pt w.val.val = t.val := by
    have fib (c : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt c.val.val = x.val := by
      rw [g.toNormalization_fromNormalization]
      exact congrArg Subtype.val (show p.an hp.over (e.pt c.val) = x from c.property)
    exact (same_branch x u r (fun c : ↥(e.pt ⁻¹' S) ↦ c.val.val)
      (continuous_subtype_val.comp continuous_subtype_val) fib zw.symm).trans hb
  refine ⟨D,inj,de,fun k ↦ preserve g (D k) (by unfold g; rw [← Category.assoc,de])
    v.val.val.val t.val (branch v.val zv) ?_⟩
  obtain ⟨w,vw,hw⟩ := move k
  rw [hw]
  exact branch w.val (zv.trans vw)

/-- The group injected upstairs is still faithful on the normalization.
In particular, passing to a finite branch over the base loses no orders.
Rigidity uses a single point over the dense open, not faithfulness of the
underlying point map on all scheme morphisms. -/
theorem faithful_branch_action (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (x : π.An s₀) (t : (e ≫ p).fromNormalization.An x.val)
    {H : Type} [Group H] (d : H →* End A) (inj : Function.Injective d)
    (de : ∀ k, d k ≫ e = e) (pres : ∀ k (z : A.pt ℂ), (e ≫ p).toNormalization.pt z = t.val →
      (e ≫ p).toNormalization.pt ((d k).pt z) = t.val) :
    ∃ D : H →* End (e ≫ p).normalization, Function.Injective D ∧
      (∀ k, (e ≫ p).toNormalization ≫ D k = d k ≫ (e ≫ p).toNormalization) ∧
      (∀ k, D k ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization) ∧
      ∀ k, (D k).pt t.val = t.val := by
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have fac (k : H) : g = (d k ≫ u) ≫ r := by
    rw [Category.assoc,g.toNormalization_fromNormalization]
    unfold g; rw [← Category.assoc,de]
  let Δ (k : H) : End g.normalization := g.normalizationDesc _ _ (fac k)
  have comm (k : H) : u ≫ Δ k = d k ≫ u := g.toNormalization_normalizationDesc ..
  have base (k : H) : Δ k ≫ r = r := g.normalizationDesc_comp ..
  let D : H →* End g.normalization := {
    toFun := Δ
    map_one' := by
      refine Scheme.Hom.normalization.hom_ext g _ _ r ?_ (base 1) (Category.id_comp _)
      rw [comm,map_one,End.one_def,End.one_def,Category.id_comp,Category.comp_id]
    map_mul' := by
      intro k l
      refine Scheme.Hom.normalization.hom_ext g _ _ r ?_ (base _) ?_
      · rw [comm,map_mul,End.mul_def,End.mul_def,Category.assoc,← comm k,← Category.assoc,
          ← comm l,Category.assoc]
      · rw [End.mul_def,Category.assoc,base,base] }
  obtain ⟨z,hz⟩ := lift_normalization g x.val t
  refine ⟨D,(injective_iff_map_eq_one _).mpr ?_,comm,base,?_⟩
  · intro k hk
    have := IsQuasiProjective.isSeparated P.π
    let a : (e ≫ P.π).An s₀ := ⟨z.val,by
      rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,z.property,x.property]⟩
    have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
    obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
      ((e.isOpenMap_an (s := s₀) (π' := P.π) rfl).image_mem_nhds (univ_mem (f := 𝓝 a)))
    apply inj
    rw [map_one]
    apply deck_eq_one_of_fixed e (d k) (de k) y.val
    symm
    apply normalization_generic hp e hy
    change u.pt y.val = u.pt ((d k).pt y.val)
    change Δ k = 1 at hk
    rw [← Scheme.pt.pt_comp,← comm,hk,End.one_def,Category.comp_id]
  · intro k
    change (Δ k).pt t.val = _
    calc
      _ = (Δ k).pt (u.pt z.val) := congrArg (Δ k).pt hz.symm
      _ = u.pt ((d k).pt z.val) := by rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
      _ = _ := pres k z.val hz

open private chart_of_germ Patch.horizontal_branch Patch.branch_orbit from ResolutionGerms

/-- A horizontal representative of the prescribed *ambient germ*, not
merely a lift through the same positive flag. -/
def Realizes {R : Scheme.{0}} {ρ : R ⟶ Sp ℂ} {F : ρ.An s₀ → Set (Fil V)}
    {y : ρ.An s₀} (d : Sheets M F y) (T : Set (ρ.An s₀)) : Prop :=
  ∃ L : ρ.An s₀ → Flag M, HorizontalInCharts L T ∧
    (∀ z ∈ T, M.orbit (L z).fil = F z) ∧
    ∀ (j : Patch M F) (g : Marking M), d.val ∈ sheet _ _ j g → L =ᶠ[𝓝 y] j.branch g

/-- Evaluate on the very same open as the section. In particular the open
is independent of the initial germ; no compactness of this open is used. -/
private theorem realize_section {R : Scheme.{0}} {ρ : R ⟶ Sp ℂ} {F : ρ.An s₀ → Set (Fil V)}
    {y : ρ.An s₀} {T : Set (ρ.An s₀)} (ho : IsOpen T)
    (sec : ExtendsOn (Point.base : FlagGerm M F → ρ.An s₀) id T y) (d : Sheets M F y) :
    Realizes d T := by
  classical
  obtain ⟨hy,all⟩ := sec
  obtain ⟨A,⟨ad,base⟩,_⟩ := all d
  let t := fun z ↦ if hz : z ∈ T then A ⟨z,hz⟩ else d.val
  have eq (z : T) : t z.val = A z := dite_eq_left z.property
  have ct : ContinuousOn t T := continuousOn_iff_continuous_domRestrict.mpr
    (A.continuous.congr (fun z ↦ (eq z).symm))
  have bt (z) (hz : z ∈ T) : (t z).base = z := by rw [eq ⟨z,hz⟩]; exact base ⟨z,hz⟩
  let L := fun z ↦ (t z).germ.value
  have local_eq (z) (hz : z ∈ T) (j : Patch M F) (g : Marking M)
      (mem : t z ∈ sheet _ _ j g) : L =ᶠ[𝓝 z] j.branch g := by
    have hc := ho.continuousOn_iff.mp ct hz
    filter_upwards [ho.eventually_mem hz, hc.eventually ((sheet_open j g j.isOpen).eventually_mem mem)]
      with u hu hgu
    exact (congrArg Germ.value hgu.2).trans (congrArg (j.branch g) (bt u hu))
  have rep (z) (hz : z ∈ T) : ∃ (j : Patch M F) (g : Marking M),
      z ∈ j.domain ∧ L =ᶠ[𝓝 z] j.branch g := by
    obtain ⟨j,g,hj,hg⟩ := (t z).represented
    exact ⟨j,g,bt z hz ▸ hj,local_eq z hz j g ⟨hj,hg⟩⟩
  refine ⟨L,?_,?_,fun j g mem ↦ local_eq y hy j g ?_⟩
  · intro z hz
    obtain ⟨j,g,hj,hg⟩ := rep z hz
    exact chart_of_germ hj (Patch.horizontal_branch j g) hg
  · intro z hz
    obtain ⟨j,g,hj,hg⟩ := rep z hz
    rw [hg.self_of_nhds]
    exact Patch.branch_orbit j g z hj
  · rwa [show t y = d.val from (eq ⟨y,hy⟩).trans ad]

/-- The pointed component of a saturated open carries every prescribed
horizontal germ, uniquely as a section. If the one fibre is connected this
component contains a whole saturated open around it, not just its centre. -/
def SingleValued (M : Model V) (f : P.π.An s₀ → π.An s₀) (period : π.An s₀ → Set (Fil V))
    (x : π.An s₀) (a : ↥(f ⁻¹' {x})) : Prop :=
  ∃ U : Set (π.An s₀), IsOpen U ∧ x ∈ U ∧ ∀ W ⊆ U, IsOpen W → x ∈ W →
    let T := connectedComponentIn (f ⁻¹' W) a.val
    ExtendsOn (Point.base : FlagGerm M (period ∘ f) → P.π.An s₀) id T a.val ∧
    (∀ d : Sheets M (period ∘ f) a.val, Realizes d T) ∧
    (_root_.IsConnected (f ⁻¹' {x}) → ∃ B : Set (π.An s₀), IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ f ⁻¹' B ⊆ T)

omit [IsOpenImmersion i] [LocallyOfFiniteType π] in
private theorem single_of_trivial (hp : P.Resolves i π p)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (triv : ∀ k : germImage h (p.an hp.over ⁻¹' {x}) a, k = 1) :
    SingleValued M (p.an hp.over) period x a := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  let := smooth_lpc P.π s₀
  let f := p.an hp.over (s := s₀)
  obtain ⟨U,hu,hx,stable⟩ := stable_germImage hp h x a
  refine ⟨U,hu,hx,?_⟩
  intro W hw ho hW T
  have hs : IsOpen (f ⁻¹' W) := ho.preimage (p.continuous_an hp.over)
  have ht : IsOpen T := hs.connectedComponentIn
  have sub : f ⁻¹' {x} ⊆ f ⁻¹' W := preimage_mono (singleton_subset_iff.mpr hW)
  have sec : ExtendsOn (Point.base : FlagGerm M (period ∘ f) → P.π.An s₀) id T a.val := by
    apply along_component h.covering continuous_id hs a.val (sub a.property)
    intro γ _ _
    let j : C(↥(f ⁻¹' W),P.π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
    let b : ↥(f ⁻¹' W) := ⟨a.val,sub a.property⟩
    have mem : mon h j b γ ∈ germImage h (f ⁻¹' {x}) a := by
      rw [← (stable W hw hW).1]
      exact ⟨γ,rfl⟩
    exact congrArg Subtype.val (triv ⟨_,mem⟩)
  refine ⟨sec,realize_section ht sec,fun hc ↦ ?_⟩
  have st : f ⁻¹' {x} ⊆ T := hc.isPreconnected.subset_connectedComponentIn a.property sub
  obtain ⟨B,hB,bx,bt⟩ := shrink_under_closed_map (p.isProperMap_an hp.over).isClosedMap ht st
  exact ⟨B ∩ W,hB.inter ho,⟨bx,hW⟩,inter_subset_right,fun _ hy ↦ bt hy.1⟩

omit [IsOpenImmersion i] [LocallyOfFiniteType π] in
/-- The obstruction is exact, even for a disconnected fibre. For necessity
it suffices to test one section on the pointed component of one open. -/
theorem singleValued_iff (hp : P.Resolves i π p)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) :
    SingleValued M (p.an hp.over) period x a ↔
      ∀ k : germImage h (p.an hp.over ⁻¹' {x}) a, k = 1 := by
  refine ⟨?_,single_of_trivial hp h x a⟩
  rintro ⟨U,hu,hx,all⟩
  let f := p.an hp.over (s := s₀)
  let S := f ⁻¹' {x}
  let T := connectedComponentIn (f ⁻¹' U) a.val
  let j : C(S,P.π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  let iT : C(T,P.π.An s₀) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨ha,sec⟩ := (all U (Subset.refl _) hu hx).1
  let t : T := ⟨a.val,ha⟩
  obtain ⟨l,hl,_⟩ := h.patch a.val univ_mem
  let d : Sheets M (period ∘ f) a.val := ⟨sectionAt _ _ l 1 ⟨a.val,hl⟩,rfl⟩
  obtain ⟨A,⟨ad,base⟩,_⟩ := sec d
  have fixed (α : Path.Homotopic.Quotient a a) : h.covering.monodromy (α.map j) d = d := by
    induction α using Path.Homotopic.Quotient.ind with
    | mk γ =>
      have sub : range (j ∘ γ) ⊆ f ⁻¹' U := by
        rintro _ ⟨v,rfl⟩
        exact preimage_mono (singleton_subset_iff.mpr hx) (γ v).property
      have mem : range (j ∘ γ) ⊆ T :=
        (isPreconnected_range (j.continuous.comp γ.continuous)).subset_connectedComponentIn
          ⟨0,congrArg j γ.source⟩ sub
      let β : Path t t := ⟨⟨fun v ↦ ⟨j (γ v),mem (mem_range_self v)⟩,
        (j.continuous.comp γ.continuous).subtype_mk _⟩,Subtype.ext (congrArg j γ.source),
          Subtype.ext (congrArg j γ.target)⟩
      have de : (⟨A t,base t⟩ : Pfiber Point.base a.val) = d := Subtype.ext ad
      rw [← de]
      exact Covering.monodromy_lift h.covering iT A A.continuous base (.mk β)
  rintro ⟨_,γ,rfl⟩
  exact image_ext d (fixed γ.toPath)

open CategoryTheory.Limits

/-- Failure at a single branch forces ramification there and excludes a
local double chart. The same faithful action excludes invariant traits for
*each* nonidentity element, including elements of composite order. -/
private theorem bad_branch (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (x : π.An s₀) (t : (e ≫ p).fromNormalization.An x.val)
    {H : Type} [Group H] (k : H) (ne : k ≠ 1) (d : H →* End A) (inj : Function.Injective d)
    (de : ∀ g, d g ≫ e = e) (pres : ∀ g (z : A.pt ℂ), (e ≫ p).toNormalization.pt z = t.val →
      (e ≫ p).toNormalization.pt ((d g).pt z) = t.val) :
    ¬ LocalDouble ((e ≫ p).normalization.Os t.val.support) ∧
    ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) ∧
    ∃ D : H →* End (e ≫ p).normalization, Function.Injective D ∧
      (∀ g, D g ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization) ∧
      (∀ g, (D g).pt t.val = t.val) ∧
      ∀ g, g ≠ 1 → ¬ InvariantTrait i (e ≫ p).fromNormalization (D g) t.val := by
  let r := e ≫ p
  have neq (g : H) (hg : g ≠ 1) : d g ≠ 1 := fun eq ↦ hg (inj (eq.trans (map_one d).symm))
  obtain ⟨z,hz⟩ := lift_normalization r x.val t
  have same := (pres k z.val hz).trans hz.symm
  refine ⟨?_,?_,?_⟩
  · intro chart
    rw [← hz,Scheme.pt.support_pt] at chart
    exact neq k ne (deck_eq_one_of_same_branch hp hd e (d k) (de k) x z chart same)
  · have : Smooth (r ≫ π) := by unfold r; rw [Category.assoc,hp.over]; infer_instance
    have : IsFinite r.fromNormalization := Positive.Whole.nf_fromNormalization r π
    let a : (e ≫ P.π).An s₀ := ⟨z.val,by
      rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,z.property,x.property]⟩
    let b : (e ≫ P.π).An s₀ := ⟨(d k).pt z.val,by
      rw [← Scheme.pt.pt_comp,← Category.assoc,de]; exact a.property⟩
    have ab : a.val ≠ b.val := fun eq ↦ neq k ne (deck_eq_one_of_fixed e (d k) (de k) z.val eq.symm)
    have ee : e.pt a.val = e.pt b.val := by
      change e.pt z.val = e.pt ((d k).pt z.val)
      rw [← Scheme.pt.pt_comp,de]
    rw [← hz]
    exact ramified_fixed hp hd e a b ab ee same.symm
  · obtain ⟨D,faith,comm,base,fix⟩ := faithful_branch_action hp hd e x t d inj de pres
    refine ⟨D,faith,base,fix,?_⟩
    intro g hg ht
    have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
    have : IsFinite (pullback.snd r i) := by unfold r; rw [← sq.isoPullback_inv_snd]; infer_instance
    obtain ⟨w,_,hw⟩ := fixed_of_trait r (d g) (D g) (comm g) (base g) t.val ht
    exact neq g hg (deck_eq_one_of_fixed e (d g) (de g) w hw)

/-- The obstruction on one connected cover, with the image group `H`.
The branch quantifier is nonvacuous even for a disconnected fibre. -/
def BranchFailure (hp : P.Resolves i π p) [IsProper p] {A : Scheme.{0}}
    (e : A ⟶ P.Y) [IsFinite e] (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (H : Type) [Group H] : Prop :=
  let r := e ≫ p
  let reached := fun t : r.fromNormalization.An x.val ↦
    ∃ z : r.An x.val, r.toNormalization.pt z.val = t.val ∧ e.pt z.val = a.val.val
  Finite H ∧ Nontrivial H ∧ (∃ t, reached t) ∧
  ∀ t : r.fromNormalization.An x.val, (_root_.IsConnected (p.an hp.over ⁻¹' {x}) ∨ reached t) →
    ¬ LocalDouble (r.normalization.Os t.val.support) ∧
    ¬ _root_.IsReduced (BranchRing r.fromNormalization t.val.support) ∧
    ∃ D : H →* End r.normalization, Function.Injective D ∧
      (∀ g, D g ≫ r.fromNormalization = r.fromNormalization) ∧
      (∀ g, (D g).pt t.val = t.val) ∧
      ∀ g, g ≠ 1 → ¬ InvariantTrait i r.fromNormalization (D g) t.val

/-- On the original resolution either every initial germ extends horizontally
on the pointed component, or the *one* detector for this resolution component
exhibits a nontrivial finite group acting faithfully at every reachable branch.
There is at least one such branch. For a connected fibre a single good branch
therefore suffices. No condition on the branches is an input to this theorem. -/
theorem local_alternative (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (w : e ≫ P.π = A.π) (_ : IsFinite e),
      Etale e ∧ ConnectedSpace A.X ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ComponentSections (Point.base : FlagGerm M (period ∘ p.an hp.over) → P.π.An s₀)
        (p.an hp.over) (e.an w) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})), Joined o a.val →
        SingleValued M (p.an hp.over) period x a ∨
        BranchFailure hp e x a (germImage h (p.an hp.over ⁻¹' {x}) a) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,w,hf,he,ca,img,sec,act⟩ := branch_transport hp h o
  refine ⟨A,e,w,hf,he,ca,img,sec,?_⟩
  intro x a oa
  by_cases yes : SingleValued M (p.an hp.over) period x a
  · exact Or.inl yes
  right
  unfold BranchFailure
  intro r reached
  obtain ⟨k,hk⟩ := not_forall.mp (mt (singleValued_iff hp h x a).mpr yes)
  refine ⟨?_,⟨k,1,hk⟩,?_,?_⟩
  · obtain ⟨U,_,hx,stable⟩ := stable_germImage hp h x a
    obtain ⟨eq,fin⟩ := stable U (Subset.refl _) hx
    rw [← eq]
    exact fin
  · obtain ⟨z⟩ := (img a.val).mpr oa
    let b : r.An x.val := ⟨z.val,by
      unfold r; rw [Scheme.pt.pt_comp,z.property]
      exact congrArg Subtype.val (show p.an hp.over a.val = x from a.property)⟩
    let t : r.fromNormalization.An x.val := ⟨r.toNormalization.pt b.val,by
      rw [← Scheme.pt.pt_comp,r.toNormalization_fromNormalization]; exact b.property⟩
    exact ⟨t,b,rfl,z.property⟩
  · intro t ht
    obtain ⟨d,inj,de,pres⟩ := act x a t ht
    exact bad_branch hp hd e x t k hk d inj de pres

end Resolution
end Positive.TheoremSix.KltTransport

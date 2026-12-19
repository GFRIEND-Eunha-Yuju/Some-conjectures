import MeridianWord

/-!
# Restriction to a model and descent of frames on punctured arcs

We compare the representation on the open complement with its restriction to
an open model using the actual punctured lift of an arc. A continuous
frame is equivalent to an equivariant product presentation of the pullback
covering. This identifies the components selected by `Split` for `Clean`.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {R s : ℝ}

section Restriction
variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {o : X} {a : A}

/-- Restrict a based representation using a comparison path to the image base. -/
def restrictRep (τ : FundamentalGroup X o →* G) (f : C(A,X)) (q : Path o (f a)) :
    FundamentalGroup A a →* G :=
  (τ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom).comp
    (FundamentalGroup.map f a)

/-- Restricting to the model and then to a disc agrees on *all* loops with
restricting directly along the projected disc. -/
theorem Disc.monodromy_restrict (τ : FundamentalGroup X o →* G) (f : C(A,X))
    (q : Path o (f a)) {L : ℂ → A} (hl : ContinuousOn L (punctured R))
    (hs : 0 < s) (hsR : s < R) (p : Path a (L s)) :
    monodromy (restrictRep τ f q) hl hs hsR p =
      monodromy τ (f.continuous.comp_continuousOn hl) hs hsR (q.trans (p.map f.continuous)) := by
  let d : C(↥(punctured R),A) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩
  let z := point hs hsR
  have repr (γ : FundamentalGroup (punctured R) z) :
      ∃ u : Path z z, FundamentalGroup.fromPath (.mk u) = γ := Quotient.exists_rep γ.toPath
  apply MonoidHom.ext
  intro γ
  obtain ⟨u,rfl⟩ := repr γ
  let w := u.map d.continuous
  let v := p.map f.continuous
  change τ (FundamentalGroup.fromPath (.mk (q.trans
    (((p.trans (w.trans p.symm)).map f.continuous).trans q.symm)))) =
    τ (FundamentalGroup.fromPath (.mk ((q.trans v).trans
      ((w.map f.continuous).trans (q.trans v).symm))))
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,Path.trans_symm]
  open Path.Homotopic.Quotient in
    simp only [mk_trans,trans_assoc,v]

end Restriction

section Geometry
variable {O Y Z A C : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y}
    {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G} {b : Arc μ (Set.range j.hom)ᶜ}

/-- Any one projected disc and any one path test `ArcTrivial`. Two projections
agree on the common punctured disc by injectivity of the open immersion. -/
theorem arcTrivial_iff_disc {l : ℂ → O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    ArcTrivial j σ b ↔ Disc.monodromy σ hl hs hsR r = 1 := by
  refine ⟨?_,fun h => ⟨R,l,s,hl,hs,hsR,r,hp,h⟩⟩
  rintro ⟨R',l',s',hl',hs',hsR',r',hp',h⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (hs'.trans hsR') (hs.trans hsR))
  obtain ⟨htR',htR⟩ := lt_min_iff.mp ht'
  have he := LoopTransport.of_pointwise (p := transverseCircle hl' ht htR')
      (q := transverseCircle hl ht htR) (fun u => (j.isOpenEmbedding_pt _).injective
        (Subtype.ext ((hp' _ (circle_mem ht htR' u)).trans (hp _ (circle_mem ht htR u)).symm)))
  have hc := ((LoopTransport.circles hl' hs' hsR' ht htR').trans he).trans
    (LoopTransport.circles hl ht htR hs hsR)
  have hh := σ.map_isConj (hc.isConj r' r)
  rw [Disc.monodromy_eq_one_iff] at h ⊢
  rw [h] at hh
  exact isConj_one_right.mp hh

/-- The actual lift in the overlap `C` is viewed in `A` by `v`. Only the
commutative square is used once that lift and the two paths are given. -/
theorem arcTrivial_iff_restriction (w : C ⟶ Z) (v : C ⟶ A) (ρ : A ⟶ O)
    (hc : v ≫ ρ ≫ j = w ≫ μ) {L : ℂ → C.ratPt} (hl : ContinuousOn L (punctured R))
    (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z)
    (hs : 0 < s) (hsR : s < R) {a : A.ratPt} (q : Path o (ρ.pt a))
    (p : Path a (v.pt (L s))) :
    ArcTrivial j σ b ↔ Disc.monodromy (restrictRep σ ⟨ρ.pt,ρ.continuous_pt _⟩ (a := a) q)
      ((v.continuous_pt _).comp_continuousOn hl) hs hsR p = 1 := by
  rw [Disc.monodromy_restrict]
  apply arcTrivial_iff_disc
  intro z hz
  change ((v ≫ ρ ≫ j).pt (L z)).val = _
  rw [hc]
  exact congrArg μ.hom.pt (hp z hz)

end Geometry
section Frames
variable {X E T : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace T]
    {π : E → X} {act : G → E → E} {x : X} {t : T}

/-- The based covering criterion, phrased as a point fixed by the image of
all loops. No connectedness of the covering space is used. -/
theorem fixed_iff_based_lift [PathConnectedSpace T] [LocallyPathConnectedSpace T]
    (hπ : IsCoveringMap π) (f : C(T,X)) (u : π ⁻¹' {f t}) :
    (∀ γ : FundamentalGroup T t, hπ.monodromy (FundamentalGroup.map f t γ).toPath u = u) ↔
      ∃ F : C(T,E), F t = u.val ∧ ∀ z, π (F z) = f z := by
  constructor
  · intro h
    have he : π u.val = f t := u.property
    have hle : (FundamentalGroup.map f t).range ≤
        (FundamentalGroup.mapOfEq ⟨π,hπ.continuous⟩ he).range := by
      rw [range_eq_stabilizer hπ u]
      rintro _ ⟨γ,rfl⟩
      exact h γ
    obtain ⟨F,⟨hF,hf⟩,_⟩ := hπ.existsUnique_continuousMap_lifts_of_range_le he hle
    exact ⟨F,hF,fun z => congrFun hf z⟩
  · rintro ⟨F,hF,hf⟩ γ
    have repr : ∃ p : Path t t, FundamentalGroup.fromPath (.mk p) = γ :=
      Quotient.exists_rep γ.toPath
    obtain ⟨p,rfl⟩ := repr
    let δ := (p.map F.continuous).cast hF.symm hF.symm
    apply hπ.monodromy_eq_of_map_eq (.mk δ)
    exact congrArg Path.Homotopic.Quotient.mk (show δ.map hπ.continuous =
      (p.map f.continuous).cast u.property u.property from Path.ext (funext fun v => hf (p v)))

/-- Transport the fibre point to the start of a local loop. Closing the loop
using the same path tests exactly whether that transported point is fixed. -/
theorem fixed_along_iff (hπ : IsCoveringMap π) (u : π ⁻¹' {x}) {y : X}
    (r : Path x y) (γ : FundamentalGroup X y) :
    hπ.monodromy γ.toPath (hπ.monodromy (.mk r) u) = hπ.monodromy (.mk r) u ↔
      hπ.monodromy ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm γ).toPath u = u := by
  let a := Path.Homotopic.Quotient.mk r
  rw [← (hπ.monodromy_bijective a.symm).injective.eq_iff,← hπ.monodromy_trans_apply,
    ← hπ.monodromy_trans_apply,← hπ.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,
    hπ.monodromy_refl]
  rfl

/-- A single section of a principal covering along `f` suffices. Translate
it by a constant deck element to prescribe its value at the base point. -/
theorem restrictRep_eq_one_iff_section [PathConnectedSpace T] [LocallyPathConnectedSpace T]
    (hπ : IsCoveringMap π) (D : Deck π act) (e : E) {H : Subgroup G}
    {τ : FundamentalGroup X (π e) →* H}
    (hτ : ∀ γ, act (τ γ).val⁻¹ e =
      (hπ.monodromyPerm (π e) γ ⟨e,rfl⟩).val)
    (f : C(T,X)) (r : Path (π e) (f t)) :
    restrictRep τ f (a := t) r = 1 ↔ ∃ F : C(T,E), ∀ z, π (F z) = f z := by
  let u : π ⁻¹' {π e} := ⟨e,rfl⟩
  have hfix (γ : FundamentalGroup X (π e)) : hπ.monodromy γ.toPath u = u ↔ τ γ = 1 := by
    constructor
    · intro h
      have h1 : (τ γ).val⁻¹ = 1 := D.free e <| (hτ γ).trans
        ((congrArg Subtype.val h).trans (D.one e).symm)
      exact Subtype.ext (inv_eq_one.mp h1)
    · intro h
      apply Subtype.ext
      exact (hτ γ).symm.trans (by rw [h,Subgroup.coe_one,inv_one]; exact D.one e)
  let v := hπ.monodromy (.mk r) u
  have hk : restrictRep τ f (a := t) r = 1 ↔
      ∀ γ : FundamentalGroup T t, hπ.monodromy (FundamentalGroup.map f t γ).toPath v = v := by
    simp only [v,fixed_along_iff,hfix]
    exact ⟨fun h γ => DFunLike.congr_fun h γ,fun h => MonoidHom.ext h⟩
  rw [hk,fixed_iff_based_lift hπ f v]
  constructor
  · rintro ⟨F,_,hF⟩
    exact ⟨F,hF⟩
  · rintro ⟨F,hF⟩
    obtain ⟨g,hg⟩ := D.fibre (F t) v.val ((hF t).trans (Eq.symm v.property))
    exact ⟨⟨act g ∘ F,(D.cont g).comp F.continuous⟩,hg,fun z => (D.proj g _).trans (hF z)⟩

/-- A product presentation of the actual pullback space over `T`. The
homeomorphism respects the base and intertwines every deck translation. -/
def FrameProduct [TopologicalSpace G] (π : E → X) (act : G → E → E) (f : T → X) : Prop :=
  ∃ Φ : (T × G) ≃ₜ {p : T × E // π p.2 = f p.1},
    (∀ z g, (Φ (z,g)).val.1 = z) ∧
    ∀ z g h, (Φ (z,g * h)).val.2 = act g (Φ (z,h)).val.2

/-- The inverse coordinate is continuous because two local lifts taking the
same value agree near that point. This works over an arbitrary test space. -/
theorem section_iff_frameProduct [TopologicalSpace G] [DiscreteTopology G]
    (hπ : IsCoveringMap π) (D : Deck π act) (f : T → X) :
    (∃ F : C(T,E), ∀ z, π (F z) = f z) ↔ FrameProduct π act f := by
  let P := {p : T × E // π p.2 = f p.1}
  constructor
  · rintro ⟨F,hF⟩
    have ex (p : P) : ∃ g, act g (F p.val.1) = p.val.2 :=
      D.fibre _ _ ((hF _).trans p.property.symm)
    choose label hlabel using ex
    have hl : Continuous label := by
      apply continuous_iff_continuousAt.mpr
      intro p
      obtain ⟨U,hU,hp,hinj⟩ := hπ.isLocalHomeomorph.isLocallyInjective p.val.2
      have h₁ : Continuous (fun q : P => act (label p) (F q.val.1)) :=
        (D.cont _).comp (F.continuous.comp continuous_subtype_val.fst)
      have h₂ : Continuous (fun q : P => q.val.2) := continuous_subtype_val.snd
      apply (continuousAt_const (y := label p)).congr_of_eventuallyEq
      have hp₁ : act (label p) (F p.val.1) ∈ U := by rw [hlabel]; exact hp
      filter_upwards [h₁.continuousAt (x := p) (hU.mem_nhds hp₁),
        h₂.continuousAt (x := p) (hU.mem_nhds hp)] with q hq hq'
      apply D.free (F q.val.1)
      exact (hlabel q).trans (hinj hq hq' ((D.proj _ _).trans
        ((hF _).trans q.property.symm))).symm
    let Φ : T × G → P := fun p => ⟨(p.1,act p.2 (F p.1)),(D.proj _ _).trans (hF _)⟩
    have hleft : Function.LeftInverse (fun p : P => (p.val.1,label p)) Φ := by
      rintro ⟨z,g⟩
      exact Prod.ext rfl (D.free (F z) (hlabel (Φ (z,g))))
    have hright : Function.RightInverse (fun p : P => (p.val.1,label p)) Φ :=
      fun p => Subtype.ext (Prod.ext rfl (hlabel p))
    have hcont : Continuous Φ := continuous_prod_of_discrete_right.mpr fun g =>
      (continuous_id.prodMk ((D.cont g).comp F.continuous)).subtype_mk _
    exact ⟨⟨⟨Φ,_,hleft,hright⟩,hcont,continuous_subtype_val.fst.prodMk hl⟩,
      fun _ _ => rfl,fun z g h => D.mul g h (F z)⟩
  · rintro ⟨Φ,base,_⟩
    refine ⟨⟨fun z => (Φ (z,1)).val.2,continuous_subtype_val.snd.comp
      (Φ.continuous.comp (continuous_id.prodMk continuous_const))⟩,fun z => ?_⟩
    exact (Φ (z,1)).property.trans (congrArg f (base z 1))

end Frames

namespace Disc

theorem pathConnected (hR : 0 < R) : PathConnectedSpace (punctured R) := by
  let F : ℝ × Circle → ℂ := fun p => (p.1 : ℂ) * (p.2 : ℂ)
  have he : punctured R = F '' (Ioo 0 R ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖,Circle.exp z.arg),⟨⟨norm_pos_iff.mpr hz.1,hz.2⟩,mem_univ _⟩,
        by simp [F,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]⟩
    · rintro ⟨⟨r,θ⟩,⟨⟨hr,hrR⟩,_⟩,rfl⟩
      exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') θ.coe_ne_zero,
        by simpa [F,abs_of_pos hr] using hrR⟩
  apply isPathConnected_iff_pathConnectedSpace.mp
  rw [he]
  exact (((convex_Ioo (0 : ℝ) R).isPathConnected (nonempty_Ioo.mpr hR)).prod
    isPathConnected_univ).image (by unfold F; fun_prop)

theorem locallyPathConnected (R : ℝ) : LocallyPathConnectedSpace (punctured R) := by
  have he : punctured R = ({0} : Set ℂ)ᶜ ∩ ball 0 R := by
    ext z
    simp [punctured,mem_ball]
  exact (show IsOpen (punctured R) from he ▸
    (isClosed_singleton.isOpen_compl.inter isOpen_ball)).locallyPathConnectedSpace

end Disc

section Model
variable {O Y Z A C : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y}
    {b : Arc μ (Set.range j.hom)ᶜ}
    {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens}

/-- Existence of the actual overlap lift is automatic on a boundary model.
The base point of the restricted representation can be fixed in advance. -/
theorem arcTrivial_iff_model_monodromy {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}
    (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ) [ConnectedSpace M.A.X]
    (ρ : M.A ⟶ O) (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    {a₀ : M.A.ratPt} (q : Path o (ρ.pt a₀)) (b : Arc M.μ (Set.range j.hom)ᶜ) :
    ArcTrivial j σ b ↔ ∃ (R : ℝ) (L : ℂ → M.C.ratPt) (s : ℝ)
      (hl : ContinuousOn L (punctured R)) (hs : 0 < s) (hsR : s < R)
      (r : Path a₀ (M.v.pt (L s))),
      (∀ z ∈ punctured R, (M.w.pt (L z)).val = b.p z) ∧
      Disc.monodromy (restrictRep σ ⟨ρ.pt,ρ.continuous_pt _⟩ (a := a₀) q)
        ((M.v.continuous_pt _).comp_continuousOn hl) hs hsR r = 1 := by
  constructor
  · intro h
    have := M.openZ
    obtain ⟨R,L,hR,hl,hp⟩ := b.punctured_lift M.w hb
    obtain ⟨s,hs,hsR⟩ := exists_between hR
    have := ret_ratPt_connected M.A
    have := ret_ratPt_locallyPathConnected M.A
    have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M.A.ratPt)
    let r := PathConnectedSpace.somePath a₀ (M.v.pt (L s))
    exact ⟨R,L,s,hl,hs,hsR,r,hp,
      (arcTrivial_iff_restriction M.w M.v ρ hc hl hp hs hsR q r).mp h⟩
  · rintro ⟨R,L,s,hl,hs,hsR,r,hp,h⟩
    exact (arcTrivial_iff_restriction M.w M.v ρ hc hl hp hs hsR q r).mpr h

variable [TopologicalSpace G] [DiscreteTopology G] {K : Type} [ConnectedSpace O.X]
    (B : FiberBundleCore K O.ratPt G)
    (hr : ∀ i j x v g, B.coordChange i j x (v * g) = B.coordChange i j x v * g)
    (e : B.TotalSpace) {H : Subgroup G} {τ : FundamentalGroup O.ratPt (B.proj e) →* H}
    (hτ : ∀ γ, retDeck B (τ γ).val⁻¹ e =
      ((projection B).monodromyPerm (B.proj e) γ ⟨e,rfl⟩).val)

include hr hτ in
/-- For the monodromy of the discrete bundle of frames (in the convention of
`LocalSystem.ret_image`), a single continuous frame on the punctured lift
is equivalent to `ArcTrivial`. Neither base paths nor a coordinate slice are
part of the test. -/
theorem arcTrivial_iff_section (w : C ⟶ Z) (v : C ⟶ A) (ρ : A ⟶ O)
    (hc : v ≫ ρ ≫ j = w ≫ μ) {L : ℂ → C.ratPt} (hR : 0 < R)
    (hl : ContinuousOn L (punctured R)) (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) :
    ArcTrivial j τ b ↔ ∃ F : C(↥(punctured R),B.TotalSpace),
      ∀ z, B.proj (F z) = ρ.pt (v.pt (L z.val)) := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  have := Disc.pathConnected hR
  have := Disc.locallyPathConnected R
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  let l := ρ.pt ∘ v.pt ∘ L
  have hl' : ContinuousOn l (punctured R) := (ρ.continuous_pt _).comp_continuousOn
    ((v.continuous_pt _).comp_continuousOn hl)
  have hp' (z) (hz : z ∈ punctured R) : (j.pt (l z)).val = μ.hom.pt (b.p z) := by
    change ((v ≫ ρ ≫ j).pt (L z)).val = _
    rw [hc]
    exact congrArg μ.hom.pt (hp z hz)
  let r := PathConnectedSpace.somePath (B.proj e) (l s)
  let f : C(↥(punctured R),O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hl'⟩
  obtain ⟨_,_,ha,ho,hi,ht,h1,hm⟩ := ret_bundle_discrete B hr
  have hd : Deck B.proj (retDeck B) := ⟨ha,ho,hi,ht,h1,hm⟩
  exact (arcTrivial_iff_disc hl' hp' hs hsR r).trans
    (restrictRep_eq_one_iff_section (projection B) hd e hτ f (t := Disc.point hs hsR) r)

include hr hτ in
/-- The pullback covering is equivariantly a product over the whole
punctured parameter disc. No connectedness of the model open is needed. -/
theorem arcTrivial_iff_frameProduct (w : C ⟶ Z) (v : C ⟶ A) (ρ : A ⟶ O)
    (hc : v ≫ ρ ≫ j = w ≫ μ) {L : ℂ → C.ratPt} (hR : 0 < R)
    (hl : ContinuousOn L (punctured R)) (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) :
    ArcTrivial j τ b ↔ FrameProduct B.proj (retDeck B)
      (fun z : ↥(punctured R) => ρ.pt (v.pt (L z.val))) := by
  obtain ⟨_,_,ha,ho,hi,ht,h1,hm⟩ := ret_bundle_discrete B hr
  have hd : Deck B.proj (retDeck B) := ⟨ha,ho,hi,ht,h1,hm⟩
  exact (arcTrivial_iff_section B hr e hτ w v ρ hc hR hl hp).trans
    (section_iff_frameProduct (projection B) hd _)

omit [ConnectedSpace O.X] in
/-- Construct the representation with the endpoint convention used here
from a bundle alone. This needs no affine or normality hypothesis. -/
theorem exists_frame_monodromy (hr : ∀ i j x v g,
    B.coordChange i j x (v * g) = B.coordChange i j x v * g) (e : B.TotalSpace) :
    ∃ (H : Subgroup G) (τ : FundamentalGroup O.ratPt (B.proj e) →* H),
      Function.Surjective τ ∧ ∀ γ, retDeck B (τ γ).val⁻¹ e =
        ((projection B).monodromyPerm (B.proj e) γ ⟨e,rfl⟩).val := by
  obtain ⟨hf,hs,ha,ho,hi,ht,h1,hm⟩ := ret_bundle_discrete B hr
  have hd : Deck B.proj (retDeck B) := ⟨ha,ho,hi,ht,h1,hm⟩
  obtain ⟨φ,_,hφ⟩ := hd.based_monodromy hf hs e
  exact ⟨φ.range,φ.rangeRestrict,φ.rangeRestrict_surjective,hφ⟩

/-- A section along `u` of the frame covering pulled back to the model open. -/
def HasModelFrame {T : Type} [TopologicalSpace T] (ρ : A ⟶ O) (u : T → A.ratPt) : Prop :=
  ∃ F : C(T,{p : A.ratPt × B.TotalSpace // B.proj p.2 = ρ.pt p.1}),
    ∀ z, (F z).val.1 = u z

include hr hτ in
/-- For an open model as in `ComparisonFor`, the test is exactly the
existence of a frame along the lift in `A` of the given transverse arc. -/
theorem arcTrivial_iff_model_frame (w : A ⟶ Z) (ρ : A ⟶ O)
    (hc : w ≫ μ = ρ ≫ j) {L : ℂ → A.ratPt} (hR : 0 < R)
    (hl : ContinuousOn L (punctured R)) (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) :
    ArcTrivial j τ b ↔ HasModelFrame B ρ (fun z : ↥(punctured R) => L z.val) := by
  rw [arcTrivial_iff_section B hr e hτ w (𝟙 A) ρ ((Category.id_comp _).trans hc.symm) hR hl hp]
  constructor
  · rintro ⟨F,hF⟩
    have hL : Continuous (fun z : ↥(punctured R) => L z.val) :=
      continuousOn_iff_continuous_domRestrict.mp hl
    exact ⟨⟨fun z => ⟨(L z.val,F z),hF z⟩,(hL.prodMk F.continuous).subtype_mk _⟩,fun _ => rfl⟩
  · rintro ⟨F,hF⟩
    exact ⟨⟨fun z => (F z).val.2,continuous_subtype_val.snd.comp F.continuous⟩,
      fun z => (F z).property.trans (congrArg ρ.pt (hF z))⟩

omit [ConnectedSpace O.X] [IsOpenImmersion j.hom] in
/-- The cartesian square in `ComparisonFor` already supplies the condition
on the complement needed by `Arc.punctured_lift`. -/
theorem complement_of_square {w : A ⟶ Z} {ρ : A ⟶ O}
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom) :
    μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range w.hom)ᶜ := by
  have h : Set.range w.hom = μ.hom ⁻¹' Set.range j.hom := by
    simpa using Scheme.image_preimage_eq_of_isPullback pb Set.univ
  rw [Set.preimage_compl,h]

include hr hτ in
/-- On the actual compactification a component is selected exactly when
one of its transverse arcs admits no continuous frame in the model pullback.
The square produces the lift, so the criterion cannot be vacuous for want of one. -/
theorem Split.mem_selected_iff_no_frame {ι : Type} {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (w : A ⟶ Z) (ρ : A ⟶ O)
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (P : Split μ (Set.range j.hom)ᶜ (Clean hs he τ)) (i : Fin P.n) :
    i ∈ P.selected ↔ ∃ (b : Arc μ (Set.range j.hom)ᶜ) (R : ℝ) (L : ℂ → A.ratPt),
      Single P.J i b ∧ 0 < R ∧ ContinuousOn L (punctured R) ∧
      (∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) ∧
      ¬ HasModelFrame B ρ (fun z : ↥(punctured R) => L z.val) := by
  have : IsOpenImmersion w.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb
    inferInstance
  have hc : w ≫ μ = ρ ≫ j := SFT.Hom.ext pb.w.symm
  rw [P.active]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨R,L,hR,hl,hp⟩ := b.punctured_lift w (complement_of_square pb)
    refine ⟨b,R,L,hb,hR,hl,hp,?_⟩
    intro hF
    exact h (((arcTrivial_iff_model_frame B hr e hτ w ρ hc hR hl hp).mpr hF).clean hs he)
  · rintro ⟨b,R,L,hb,hR,hl,hp,h⟩
    exact ⟨b,hb,mt ((clean_iff_arcTrivial hs he).trans
      (arcTrivial_iff_model_frame B hr e hτ w ρ hc hR hl hp)).mp h⟩

end Model

#print axioms Disc.monodromy_restrict
#print axioms arcTrivial_iff_restriction
#print axioms arcTrivial_iff_model_monodromy
#print axioms restrictRep_eq_one_iff_section
#print axioms arcTrivial_iff_frameProduct
#print axioms exists_frame_monodromy
#print axioms arcTrivial_iff_model_frame
#print axioms Split.mem_selected_iff_no_frame
end
end Positive.Active

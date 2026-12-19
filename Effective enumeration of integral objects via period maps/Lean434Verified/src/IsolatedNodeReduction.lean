import TheoremSixReduction

/-!
# §6. Lifts on an entire modified node

Keep the germ covering upstairs, including above the exceptional set. The
isomorphism open is only used for discreteness and rank. In particular there
is no analytic normality test on a component of a closed node.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

namespace NodeCharts
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ}
    {obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b)}

/-- Recover the actual domain, not just the compact dual, on the entire
lifting neighbourhood. No hypothesis about the size of a fibre is needed. -/
theorem representative (hl : letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' obs y)) (x : π.An (Sp.pt (.id ℂ))) :
    Nonempty (Representative D b Γ hΓ obs x) := by
  classical
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  obtain ⟨U,ho,hx,F,hh,hq⟩ := hl x
  change ∀ y ∈ U, MulAction.orbit Γ (F y) = Subtype.val '' obs y at hq
  have pure (y) (hy : y ∈ U) : D.Pure b (F y).fil := by
    have mem : F y ∈ Subtype.val '' obs y := by
      rw [← hq y hy]
      exact MulAction.mem_orbit_self _
    obtain ⟨p,_,eq⟩ := mem
    rw [← eq]
    exact p.property
  let P (y) : D.Domain b := if h : y ∈ U then ⟨F y,pure y h⟩ else ⟨F x,pure x hx⟩
  have ep (y) (hy : y ∈ U) : (P y).val = F y := by simp [P,hy]
  have plot {n : ℕ} (φ : Cn n → π.An (Sp.pt (.id ℂ))) (t : Cn n)
      (ht : HolAt φ t) (hu : φ t ∈ U) : Horizontal (fun w ↦ (F (φ w)).fil) t := by
    obtain ⟨_,c,hc,h⟩ := hh _ hu
    apply (h.comp (φ := c ∘ φ) (z := t) ((c.regAt hc).comp ht).analyticAt).congr
    filter_upwards [ht.continuousAt.eventually (c.eventually_left_inv hc)] with w hw
    exact congrArg (fun z ↦ (F z).fil) hw
  refine ⟨⟨U,ho,hx,P,?_,?_,?_⟩⟩
  · intro y hy
    obtain ⟨_,c,hc,_⟩ := hh y hy
    have hd := c.symm_regAt (c.map_source hc)
    have hm : c.symm (c y) ∈ U := by rwa [c.left_inv hc]
    have h : HolAt (F ∘ c.symm) (c y) := by
      apply flag_horizontal_hol
      filter_upwards [hd.eventually,hd.continuousAt.eventually (ho.eventually_mem hm)] with z hz hu
      exact plot c.symm z hz hu
    apply regAt_subtype.mpr
    apply (h.comp (c.regAt hc)).congr
    filter_upwards [ho.eventually_mem hy,c.eventually_left_inv hc] with z hz he
    exact (congrArg F he).trans (ep z hz).symm
  · intro y hy
    obtain ⟨n,c,hc,h⟩ := hh y hy
    refine ⟨n,c,hc,h.congr ?_⟩
    have hm : c.symm (c y) ∈ U := by rwa [c.left_inv hc]
    filter_upwards [(c.symm_regAt (c.map_source hc)).continuousAt.eventually (ho.eventually_mem hm)]
      with z hz
    exact congrArg Flag.fil (ep _ hz).symm
  · intro y hy
    apply Subtype.val_injective.image_injective
    rw [Pure.forget_orbit D b Γ hΓ,ep y hy,hq y hy]

open Q478.Res.LiftGerm

/-- The connected charts cover *all* points, including exceptional ones. -/
def patch (H : ∀ x, Representative D b Γ hΓ obs x) (x) :=
  connectedComponentIn (H x).U x

def branch (H : ∀ x, Representative D b Γ hΓ obs x) (x : π.An (Sp.pt (.id ℂ))) (g : Γ)
    (z : π.An (Sp.pt (.id ℂ))) : Flag (D.model b) :=
  letI := D.flagAction b Γ hΓ
  g • ((H x).F z).val

variable (H : ∀ x, Representative D b Γ hΓ obs x)

theorem mem (x) : x ∈ patch H x := mem_connectedComponentIn (H x).mem

theorem op [Smooth π] (x) : IsOpen (patch H x) := by
  let := smooth_lpc π (Sp.pt (.id ℂ))
  exact (H x).op.connectedComponentIn

theorem sub (x) : patch H x ⊆ (H x).U := connectedComponentIn_subset _ _

theorem horizontal (x) (g : Γ) : HorizontalInCharts (branch H x g) (patch H x) := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  exact Prescribed.translate hm (fun z h ↦ (H x).hor z (sub H x h)) g

theorem orbit (x) (g : Γ) (z) (hz : z ∈ patch H x) :
    letI := D.flagAction b Γ hΓ
    MulAction.orbit Γ (branch H x g z) = Subtype.val '' obs z := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  unfold branch
  rw [MulAction.orbit_smul,← Pure.forget_orbit D b Γ hΓ,(H x).proj z (sub H x hz)]

/-- The sheets are germs of translates by the prescribed group, not group
labels. This allows nontrivial stabilizers and non-discrete period fibres. -/
theorem covering [Smooth π] [Countable Γ] :
    IsCoveringMap (Point.base : Point (patch H) (branch H) → π.An (Sp.pt (.id ℂ))) := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  let := smooth_lpc π (Sp.pt (.id ℂ))
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  refine Q478.Res.LiftGerm.covering (op H) (fun y ↦ ⟨y,mem H y⟩) ?_ ?_
  · intro i j a y hy hj
    obtain ⟨O,⟨ho,hyo,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
      (((op H i).inter (op H j)).mem_nhds ⟨hy,hj⟩)
    obtain ⟨g,eg⟩ := Prescribed.overlap (F := branch H i a) (G := fun z ↦ ((H j).F z).val)
      hm ho hc (fun z hz ↦ horizontal H i a z (hs hz).1)
      (fun z hz ↦ (H j).hor z (sub H j (hs hz).2)) (by
        intro z hz
        rw [orbit H i a z (hs hz).1,← Pure.forget_orbit D b Γ hΓ,
          (H j).proj z (sub H j (hs hz).2)])
    exact ⟨g,(ho.eventually_mem hyo).mono fun _ hw ↦ eg hw⟩
  · intro i a c y hy he
    exact horizontal_eqOn (op H i) isPreconnected_connectedComponentIn
      (horizontal H i a) (horizontal H i c) hy he

/-- This covering has no empty fibres, even away from the rank locus. -/
theorem onto : Function.Surjective
    (Point.base : Point (patch H) (branch H) → π.An (Sp.pt (.id ℂ))) :=
  fun x ↦ ⟨sectionAt (patch H) (branch H) x 1 ⟨x,mem H x⟩,rfl⟩
end NodeCharts

open Q478.Res.LiftGerm
/-! ## Descent of germs, rather than of group labels, along a resolved arrow -/
namespace NodeCharts

/-- This is weaker than openness at exceptional points. -/
def HasOpenImagePart {T X : Type} [TopologicalSpace T] [TopologicalSpace X] (k : T → X) : Prop :=
  ∀ O, IsOpen O → O.Nonempty → ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ k '' O

/-- Both vertical maps are modifications, while the lower horizontal map
is open. Work on the two injectivity loci only to find an open image part. -/
theorem image_part_of_square {T X Y Z : Type} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {d : T → Y} {q : X → Z} {k : T → X} {s : Y → Z}
    {U : Set Y} {V : Set Z} (hd : IsProperMap d) (sd : Function.Surjective d)
    (ou : IsOpen U) (id' : InjOn d (d ⁻¹' U)) (du : Dense (d ⁻¹' U))
    (cq : Continuous q) (sq : Function.Surjective q) (ov : IsOpen V) (dv : Dense V)
    (iq : InjOn q (q ⁻¹' V)) (os : IsOpenMap s) (comm : ∀ z, q (k z) = s (d z)) :
    HasOpenImagePart k := by
  intro O ho hn
  let G := U ∩ (d '' Oᶜ)ᶜ
  have og : IsOpen G := ou.inter (hd.isClosedMap _ ho.isClosed_compl).isOpen_compl
  have ng : G.Nonempty := by
    obtain ⟨t,ht,hu⟩ := du.inter_open_nonempty _ ho hn
    refine ⟨d t,hu,?_⟩
    rintro ⟨w,hw,ew⟩
    exact hw (id' (show d w ∈ U by rw [ew]; exact hu) hu ew ▸ ht)
  have nz := dv.inter_open_nonempty _ (os G og) (ng.image s)
  refine ⟨_,((os G og).inter ov).preimage cq,nz.preimage sq,?_⟩
  rintro x ⟨⟨y,hy,he⟩,hx⟩
  obtain ⟨t,rfl⟩ := sd y
  have eq := (comm t).trans he
  exact ⟨t,by_contra fun h ↦ hy.2 ⟨t,h,rfl⟩,iq (show q (k t) ∈ V by rwa [eq]) hx eq⟩

variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b)}
    {T : Type} [TopologicalSpace T] {k l m : T → π.An (Sp.pt (.id ℂ))}
    (H : ∀ x, Representative D b Γ hΓ obs x)

/-- An actual topological pullback of the germ space. -/
abbrev Along (k : T → π.An (Sp.pt (.id ℂ))) :=
  {w : T × Point (patch H) (branch H) // w.2.base = k w.1}

/-- Same basepoint, and equal *germs* after pullback (not just equal values). -/
def Related (p : Along H k) (q : Along H l) : Prop :=
  p.val.1 = q.val.1 ∧ ∃ i a j b,
    p.val.2 ∈ sheet (patch H) (branch H) i a ∧ q.val.2 ∈ sheet (patch H) (branch H) j b ∧
    branch H i a ∘ k =ᶠ[𝓝 p.val.1] branch H j b ∘ l

variable {H}

theorem Related.symm {p : Along H k} {q : Along H l} (e : Related H p q) : Related H q p := by
  obtain ⟨h,i,a,j,b,hp,hq,eq⟩ := e
  exact ⟨h.symm,j,b,i,a,hq,hp,h ▸ eq.symm⟩

/-- Composition does not require unique translating group elements. -/
theorem Related.trans (cl : Continuous l) {p : Along H k} {q : Along H l} {r : Along H m}
    (e : Related H p q) (e' : Related H q r) : Related H p r := by
  obtain ⟨h,i,a,j,b,hp,hq,eq⟩ := e
  obtain ⟨h',u,c,v,d,hu,hv,eq'⟩ := e'
  have mid : branch H j b =ᶠ[𝓝 q.val.2.base] branch H u c :=
    Germ.coe_eq.mp (hq.2.symm.trans hu.2)
  rw [q.property] at mid
  rw [h] at eq
  refine ⟨h.trans h',i,a,v,d,hp,hv,?_⟩
  rw [h]
  exact (eq.trans (mid.comp_tendsto cl.continuousAt)).trans eq'

/-- Pullback is faithful even at a point where the resolved endpoint drops
rank. A small open image part suffices, by the horizontal identity theorem. -/
theorem Related.eq [Smooth π] (ck : Continuous k) (hk : HasOpenImagePart k)
    {p q : Along H k} (e : Related H p q) : p = q := by
  let := smooth_lpc π (Sp.pt (.id ℂ))
  obtain ⟨h,i,a,j,b,hp,hq,eq⟩ := e
  have base := p.property.trans ((congrArg k h).trans q.property.symm)
  have hm : p.val.2.base ∈ patch H i ∩ patch H j := ⟨hp.1,base.symm ▸ hq.1⟩
  obtain ⟨U,⟨ho,hmem,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis _).mem_iff.mp
    (((op H i).inter (op H j)).mem_nhds hm)
  have hu : k p.val.1 ∈ U := p.property ▸ hmem
  obtain ⟨O,sub,oo,hmO⟩ := mem_nhds_iff.mp
    ((ck.continuousAt.eventually (ho.eventually_mem hu)).and eq)
  obtain ⟨V,ov,⟨y,hy⟩,sv⟩ := hk O oo ⟨_,hmO⟩
  have hv (z) (hz : z ∈ V) : z ∈ U ∧ branch H i a z = branch H j b z := by
    obtain ⟨t,ht,rfl⟩ := sv hz
    exact sub ht
  have same : EqOn (branch H i a) (branch H j b) U :=
    horizontal_eqOn ho hc.isPreconnected (fun z hz ↦ horizontal H i a z (hs hz).1)
      (fun z hz ↦ horizontal H j b z (hs hz).2) (hv y hy).1
      ((ov.eventually_mem hy).mono fun z hz ↦ (hv z hz).2)
  have h' : p.val.2 ∈ sheet (patch H) (branch H) j b :=
    ⟨hm.2,hp.2.trans (Germ.coe_eq.mpr ((ho.eventually_mem hmem).mono fun _ hz ↦ same hz))⟩
  exact Subtype.ext (Prod.ext h (sheet_inj j b h' hq base))

theorem Related.unique [Smooth π] (ck : Continuous k) (cl : Continuous l)
    (hl : HasOpenImagePart l) {p : Along H k} {q q' : Along H l}
    (e : Related H p q) (e' : Related H p q') : q = q' :=
  (e.symm.trans ck e').eq cl hl

/-- Equality after pullback gives a locally constant sheet choice. -/
theorem Related.continuous [Smooth π] (ck : Continuous k) (cl : Continuous l)
    (hl : HasOpenImagePart l) {f : Along H k → Along H l} (e : ∀ p, Related H p (f p)) :
    Continuous f := by
  have ca : Continuous (fun p : Along H k ↦ p.val.1) := continuous_fst.comp continuous_subtype_val
  have cb : Continuous (fun p : Along H k ↦ p.val.2) := continuous_snd.comp continuous_subtype_val
  have fst : Continuous (fun p ↦ (f p).val.1) := ca.congr fun p ↦ (e p).1
  have snd : Continuous (fun p ↦ (f p).val.2) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ tendsto_nhds.mpr ?_
    intro S ho hs
    obtain ⟨h,i,a,j,b,hp,hq,eq⟩ := e p
    let G := Subtype.val '' (sectionAt (patch H) (branch H) j b ⁻¹' S)
    have og : IsOpen G := (op H j).isOpenMap_subtype_val _ (Q478.Res.LiftGerm.open_iff.mp ho j b)
    have hg : l p.val.1 ∈ G := by
      have he : sectionAt (patch H) (branch H) j b ⟨(f p).val.2.base,hq.1⟩ = (f p).val.2 :=
        sheet_inj j b (show sectionAt (patch H) (branch H) j b ⟨(f p).val.2.base,hq.1⟩ ∈
          sheet (patch H) (branch H) j b from ⟨hq.1,rfl⟩) hq rfl
      refine ⟨⟨_,hq.1⟩,?_,(f p).property.trans (congrArg l h.symm)⟩
      rw [mem_preimage,he]
      exact hs
    filter_upwards [cb.continuousAt.eventually ((sheet_open i a (op H i)).eventually_mem hp),
      (cl.comp ca).continuousAt.eventually (og.eventually_mem hg),
      ca.continuousAt.eventually (eventually_eventually_nhds.mpr eq)] with p' hp' hg' eq'
    obtain ⟨y,hy,ey⟩ := hg'
    let q : Along H l := ⟨(p'.val.1,sectionAt (patch H) (branch H) j b y),ey⟩
    have rel : Related H p' q := ⟨rfl,i,a,j,b,hp',⟨y.property,rfl⟩,eq'⟩
    change (f p').val.2 ∈ S
    rw [(e p').unique ck cl hl rel]
    exact hy
  exact (fst.prodMk snd).subtype_mk (fun p ↦ (f p).property)

section Refinement
variable {S : Type} [TopologicalSpace S] {x y : S → π.An (Sp.pt (.id ℂ))}
    {e : Along H k ≃ₜ Along H l} (he : ∀ p, Related H p (e p))

/-- Pull the arrow comparison back to a test space, keeping the actual
endpoints explicit so comparisons over different arrows can be composed. -/
def reindex (a : S → T) (h₀ : k ∘ a = x) (h₁ : l ∘ a = y) (p : Along H x) : Along H y := by
  let q : Along H k := ⟨(a p.val.1,p.val.2),p.property.trans (congrFun h₀.symm _)⟩
  exact ⟨(p.val.1,(e q).val.2),(e q).property.trans
    ((congrArg l (he q).1.symm).trans (congrFun h₁ p.val.1))⟩

/-- Equality of pulled-back germs survives arbitrary continuous base change. -/
theorem reindex_related {a : S → T} (ca : Continuous a) (h₀ : k ∘ a = x)
    (h₁ : l ∘ a = y) (p : Along H x) : Related H p (reindex he a h₀ h₁ p) := by
  subst x y
  let q : Along H k := ⟨(a p.val.1,p.val.2),p.property⟩
  obtain ⟨_,i,g,j,h,hi,hj,eq⟩ := he q
  exact ⟨rfl,i,g,j,h,hi,hj,eq.comp_tendsto (ca.continuousAt (x := p.val.1))⟩

/-- Cocycle on any common refinement of two arrows and their composite.
Only the last endpoint must detect germs. No compatibility of group labels
or cocycle for the chosen homeomorphism is assumed. -/
theorem reindex_cocycle [Smooth π] (ck : Continuous k) (cl : Continuous l)
    {a b c : S → T} (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (ab : l ∘ a = k ∘ b) (ac : k ∘ a = k ∘ c) (bc : l ∘ b = l ∘ c)
    (hz : HasOpenImagePart (l ∘ c)) :
    reindex he b rfl bc ∘ reindex he a ac ab = reindex he c rfl rfl := by
  funext p
  exact ((reindex_related he ca ac ab p).trans (ck.comp cb)
    (reindex_related he cb rfl bc _)).unique (ck.comp cc) (cl.comp cc) hz
      (reindex_related he cc rfl rfl p)
end Refinement

variable (H) {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [Smooth ρ] {u v : Y ⟶ X}

/-- A lift of each germ exists over *every* arrow point. -/
theorem exists_related [Smooth π] [Countable Γ] (wu : u ≫ π = ρ) (wv : v ≫ π = ρ)
    (ha : ∀ z, obs (u.an wu z) = obs (v.an wv z)) (p : Along H (u.an wu)) :
    ∃ q : Along H (v.an wv), Related H p q := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  let := smooth_lpc ρ (Sp.pt (.id ℂ))
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  obtain ⟨i,a,hi,hg⟩ := p.val.2.represented
  let j := v.an wv p.val.1
  have hu : u.an wu p.val.1 ∈ patch H i := p.property ▸ hi
  obtain ⟨O,⟨ho,hz,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis p.val.1).mem_iff.mp
    ((((op H i).preimage (u.continuous_an wu)).inter
      ((op H j).preimage (v.continuous_an wv))).mem_nhds ⟨hu,mem H j⟩)
  have left := horizontal_along u wu (horizontal H i a) (D := O) (fun _ h ↦ (hs h).1)
  have right := horizontal_along v wv (H j).hor (D := O) (fun _ h ↦ sub H j (hs h).2)
  obtain ⟨g,eg⟩ := Prescribed.overlap hm ho hc left right (by
    intro z h
    simp only [Function.comp_apply]
    rw [orbit H i a _ (hs h).1,← Pure.forget_orbit D b Γ hΓ,
      (H j).proj _ (sub H j (hs h).2),ha z])
  exact ⟨⟨(p.val.1,sectionAt (patch H) (branch H) j g ⟨j,mem H j⟩),rfl⟩,
    rfl,i,a,j,g,⟨hi,hg⟩,⟨mem H j,rfl⟩,(ho.eventually_mem hz).mono fun _ h ↦ eg h⟩

/-- The comparison is a unique isomorphism over the arrow space; it is not
an arbitrary choice of an isometry at each point. -/
theorem pullback_iso [Smooth π] [Countable Γ] (wu : u ≫ π = ρ) (wv : v ≫ π = ρ)
    (hu : HasOpenImagePart (u.an (s := Sp.pt (.id ℂ)) wu))
    (hv : HasOpenImagePart (v.an (s := Sp.pt (.id ℂ)) wv))
    (ha : ∀ z, obs (u.an wu z) = obs (v.an wv z)) :
    ∃! e : Along H (u.an wu) ≃ₜ Along H (v.an wv), ∀ p, Related H p (e p) := by
  choose f hf using exists_related H wu wv ha
  choose g hg using exists_related H wv wu (fun z ↦ (ha z).symm)
  have cu := u.continuous_an (s := Sp.pt (.id ℂ)) wu
  have cv := v.continuous_an (s := Sp.pt (.id ℂ)) wv
  let e : Along H (u.an wu) ≃ₜ Along H (v.an wv) :=
    { toFun := f, invFun := g
      left_inv := fun p ↦ (hg _).unique cv cu hu (hf p).symm
      right_inv := fun p ↦ (hf _).unique cu cv hv (hg p).symm
      continuous_toFun := Related.continuous cu cv hv hf
      continuous_invFun := Related.continuous cv cu hu hg }
  exact ⟨e,hf,fun e' he' ↦ Homeomorph.ext fun p ↦ (he' p).unique cu cv hv (hf p)⟩
end NodeCharts


namespace Part.Arrows
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp} (E : A.Arrows)

/-- One prescribed transition on each connected open, for any two charts,
including charts centred over the exceptional set. -/
def Transitions (E : A.Arrows) (H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∀ i j (O : Set (E.T.π.An (Sp.pt (.id ℂ)))), IsOpen O → _root_.IsConnected O →
    MapsTo (E.u.an E.wu) O (H i).U → MapsTo (E.v.an E.wv) O (H j).U →
    ∃ g : Γ, ∀ z ∈ O, (H i).F (E.u.an E.wu z) = g • (H j).F (E.v.an E.wv z)

/-- Every arrow admits a neighbourhood of comparison. Neither endpoint
is required to be in the isomorphism open. -/
theorem Transitions.at_arrow {E : A.Arrows}
    {H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x} (tr : E.Transitions H)
    (z : E.T.π.An (Sp.pt (.id ℂ))) :
    letI := D.domainAction b Γ hΓ
    let F := H (E.u.an E.wu z)
    let G := H (E.v.an E.wv z)
    ∃ O, IsOpen O ∧ _root_.IsConnected O ∧ z ∈ O ∧
      MapsTo (E.u.an E.wu) O F.U ∧ MapsTo (E.v.an E.wv) O G.U ∧
      ∃ g : Γ, ∀ w ∈ O, F.F (E.u.an E.wu w) = g • G.F (E.v.an E.wv w) := by
  let := D.domainAction b Γ hΓ
  let := smooth_lpc E.T.π (Sp.pt (.id ℂ))
  let F := H (E.u.an E.wu z)
  let G := H (E.v.an E.wv z)
  obtain ⟨O,⟨ho,hz,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
    (((F.op.preimage (E.u.continuous_an E.wu)).inter
      (G.op.preimage (E.v.continuous_an E.wv))).mem_nhds ⟨F.mem,G.mem⟩)
  have hu : MapsTo (E.u.an E.wu) O F.U := fun _ h ↦ (hs h).1
  have hv : MapsTo (E.v.an E.wv) O G.U := fun _ h ↦ (hs h).2
  exact ⟨O,ho,hc,hz,hu,hv,tr _ _ O ho hc hu hv⟩

/-- Generic openness of the two resolved endpoint maps follows from the
resolution squares; neither map has to be étale on the exceptional locus. -/
theorem endpoint_images :
    NodeCharts.HasOpenImagePart (E.u.an (s := Sp.pt (.id ℂ)) E.wu) ∧
    NodeCharts.HasOpenImagePart (E.v.an (s := Sp.pt (.id ℂ)) E.wv) := by
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  obtain ⟨ov,dv,cq,sq,iq,_⟩ := analytic_resolution A.resolves (Sp.pt (.id ℂ)) A.dense
  obtain ⟨ou,_,hd,sd,id',du⟩ := analytic_resolution E.resolves (Sp.pt (.id ℂ)) E.dense
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  exact ⟨NodeCharts.image_part_of_square hd sd ou id' du cq.continuous sq ov dv iq
      su.isOpenMap E.source_eq,
    NodeCharts.image_part_of_square hd sd ou id' du cq.continuous sq ov dv iq
      tv.isOpenMap E.target_eq⟩

/-- The covering and the arrow comparisons use the same representatives. -/
def Global (E : A.Arrows) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
  ∃ H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x,
    let π := (Point.base : Point (NodeCharts.patch H) (NodeCharts.branch H) →
      A.N.π.An (Sp.pt (.id ℂ)))
    IsCoveringMap π ∧ Function.Surjective π ∧ E.Transitions H ∧
      ∃! e : NodeCharts.Along H (E.u.an E.wu) ≃ₜ NodeCharts.Along H (E.v.an E.wv),
        ∀ p, NodeCharts.Related H p (e p)

theorem global_of_flags [Countable Γ] (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : letI := D.flagAction b Γ hΓ
          Prescribed.Lifts Γ (fun y ↦ Subtype.val '' period (A.toAtlas y))) :
    E.Global D b Γ hΓ period := by
  let := D.flagAction b Γ hΓ
  let := D.domainAction b Γ hΓ
  let H := fun x ↦ Classical.choice (NodeCharts.representative (obs := period ∘ A.toAtlas)
    (hΓ := hΓ) hl x)
  refine ⟨H,NodeCharts.covering H,NodeCharts.onto H,?_,
    NodeCharts.pullback_iso H E.wu E.wv E.endpoint_images.1 E.endpoint_images.2
      (E.period_eq l hs ht ha)⟩
  intro i j O ho hc hu hv
  exact E.transition l hs ht ha (H i).hor (H j).hor (H i).proj (H j).proj ho hc hu hv
end Part.Arrows

/-- `isolated_nodes` supplies the dense rank locus, the zero summand and the
resolved arrows. The sole extra test here is on the original resolution:
no `Test P`, no descent through a singular normalization, and no assumption
of discreteness on exceptional fibres. -/
theorem isolated_nodes_global [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : StableOff J i hΓ period) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) C.hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧ E.Global D b Γ hΓ period := by
  obtain ⟨C,nodes⟩ := isolated_nodes hr hi dim hf ha hl
  refine ⟨C,?_⟩
  intro B I _ f _ l hu hv
  obtain ⟨S,hzero,A,E,sat,fin,rank,pos,matched⟩ := nodes I f l hu hv
  obtain ⟨us,ut⟩ := S.restrict_squares f l hu hv
  exact ⟨S,hzero,A,E,sat,fin,rank,pos,matched,
    E.global_of_flags _ us ut ha (C.part_flags A hl hs)⟩

/-- If the *given* lift is already on a resolution over the full smooth
locus, take that very model for all nodes. There is no comparison descent
and hence no stabilizer test in this special case. No second lift is used. -/
theorem isolated_nodes_on_smooth_locus [IsAffine R.U] [Countable Γ]
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over)) :
    ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B) [AlgebraicGeometry.IsReduced I.obj.X]
      (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R),
      l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧ E.Global D b Γ hΓ period := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine J.reduced.obj.X := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsQuasiProjective J.reduced.obj.π := IsQuasiProjective.of_affine _
  have := J.reduced_obj_isReduced
  have hi : DenseRange J.reduced.obj.π.smoothLocus.ι := by
    rw [DenseRange,J.reduced.obj.π.smoothLocus.range_ι]
    exact J.reduced.obj.π.dense_smoothLocus_of_perfectField
  obtain ⟨T,a,c,h⟩ := common_models hi hp hp
  let C : Comparison J hp := ⟨P,p,hp,P.j,hp.isPullback,P.dense,T,a,c,h⟩
  intro B I _ f _ l hu hv
  obtain ⟨S⟩ := split_exists I
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  obtain ⟨A,⟨E⟩⟩ := S.modify hp f dim
  obtain ⟨us,ut⟩ := S.restrict_squares f l hu hv
  have rank := C.part_rank A hf hl
  refine ⟨S,S.zero_lifts f hp hi hl,A,E,A.saturated _ us ut,(A.fibres hf).2.2,rank,?_,
    C.matched_dense E _ us ut hf ha hl,E.global_of_flags _ us ut ha (A.pure hl).flags⟩
  intro hd
  have : Nonempty S.complex.obj.X := S.nonempty hd
  have := A.surj
  have : Nonempty A.N.Y := A.q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType A.N.π
  have : Nonempty (A.N.π.An (Sp.pt (.id ℂ))) := (A.N.π.denseRange_anSupport _).nonempty
  obtain ⟨y,hy⟩ := rank.nonempty
  exact ⟨y,(interior_subset hy).1,(interior_subset hy).2⟩

#print axioms isolated_nodes_on_smooth_locus
#print axioms isolated_nodes_global
#print axioms NodeCharts.pullback_iso
#print axioms NodeCharts.reindex_cocycle
end Positive.TheoremSix.Isolated
end

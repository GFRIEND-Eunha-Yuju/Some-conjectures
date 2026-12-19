import SixModificationBridge
import OAI.NumberTheory.Transcendence.Geo.Resolution.Journey
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# §6.1. Descent to the fixed modification

The comparison is projective over a smooth target. Resolve the rational section
on that target by principalizing its homogeneous coordinates. It is the resulting
tower, not the given comparison morphism, whose fibres are used for continuation.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.TheoremSix
namespace FibreModification
open Scheme.IdealSheafData

section Principalization
open Resolution
variable {U : Scheme.{0}} {X Y : Scene ℂ}

/-- A lifted dense open is still dense: outside the exceptional Cartier
ideal this follows by the open isomorphism, and its complement has no interior. -/
private theorem dense_step (s : Step X Y) {j : U ⟶ X.X} (hd : DenseRange j)
    {k : U ⟶ Y.X} (hk : range k = s.f ⁻¹' range j) : DenseRange k := by
  let V : X.X.Opens := s.C.support.compl
  let W := s.f ⁻¹ᵁ V
  have := s.blow.isIso_restrict V (fun _ hx ↦ hx)
  have dW : DenseRange W.ι := by
    rw [DenseRange,W.range_ι]
    have h := s.blow.isCartier.dense_compl
    rw [support_comap] at h
    exact h
  have d := (show Dense (range j) from hd).preimage (s.f ∣_ V ≫ V.ι).isOpenMap
  rw [(isPullback_morphismRestrict s.f V).w] at d
  intro y
  refine closure_minimal (s := range W.ι) ?_ isClosed_closure (dW y)
  rintro _ ⟨z,rfl⟩
  change z ∈ W.ι ⁻¹' closure (range k)
  refine closure_minimal ?_ (isClosed_closure.preimage W.ι.continuous) (d z)
  intro z' hz
  change W.ι z' ∈ closure (range k)
  apply subset_closure
  rw [hk]
  exact hz

/-- Keep track both of the dense section and of the actual total ideal.
Each step of `Run False` divides the controlled transform by one exceptional
factor. On the final smooth source, cancellation is justified by the
scheme-theoretically dense section, not by flatness of later blowups. -/
private theorem tower_of_run {I : X.X.IdealSheafData} (r : Run False X I)
    (j : U ⟶ X.X) [IsOpenImmersion j] (hd : DenseRange j)
    (unit : ∀ u, I.stalk (j u) = ⊤) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X.X) (a : U ⟶ Z), Tower t ∧ Smooth (t ≫ X.π) ∧
      DenseRange a ∧ a ≫ t = j ∧ (I.comap t).IsCartier := by
  induction r with
  | @finish X I h =>
    have hi : I = ⊤ := ext_stalk fun x ↦ ((Scene.good_normal x).mp (h x)).trans (stalk_top x).symm
    refine ⟨X.X,𝟙 _,j,.single (.mono _),by rw [Category.id_comp]; infer_instance,
      hd,Category.comp_id _,?_⟩
    rw [Scheme.IdealSheafData.comap_id,hi]
    exact isCartier_top
  | @step X Y I s ok _ ih =>
    have av : s.Avoids j := fun u ↦ ok.avoids _ (.inl (unit u))
    obtain ⟨k,hk,ek,rk⟩ := s.lift av
    have dk := dense_step s hd rk
    have esk (u : U) : s.f (k u) = j u := by rw [← Scheme.Hom.comp_apply,ek]
    have away (u : U) : s.C.stalk (s.f (k u)) = ⊤ := by rw [esk]; exact av u
    obtain ⟨Z,t,a,ht,sm,da,ea,ct⟩ := ih k dk (fun u ↦ by
      rw [s.transform_off (away u),stalk_comap,show I.stalk (s.f (k u)) = ⊤ by rw [esk,unit],Ideal.map_top])
    have hs := Tower.blowup s.blow s.center.smoothIdeal ((show Dense (range j) from hd).mono (by
      rintro _ ⟨u,rfl⟩ hu
      exact (mem_support_iff_stalk_ne_top _).mp hu (av u)))
    refine ⟨Z,t ≫ s.f,a,ht.comp hs,by rw [Category.assoc,s.over]; exact sm,da,
      by rw [← Category.assoc,ea,ek],?_⟩
    rw [Scheme.IdealSheafData.comap_comp,s.map_factor ok.le,comap_mul]
    refine IsCartier.mul ?_ ct
    have := Smooth.isReduced (t ≫ Y.π)
    have := LocallyOfFiniteType.isLocallyNoetherian (t ≫ Y.π)
    have : IsDominant a := ⟨da⟩
    have := IsSchemeTheoreticallyDominant.of_isDominant a
    apply isCartier_of_comap a a.ker_eq_bot _ (fg _) _
    · rw [← Scheme.IdealSheafData.comap_comp,ea]
      have e : s.exceptional.comap k = ⊤ := by
        apply ext_stalk
        intro u
        rw [stalk_comap,Step.exceptional,stalk_comap,away,Ideal.map_top,Ideal.map_top,stalk_top]
      rw [e]
      exact isCartier_top
    · intro z
      obtain ⟨b,_,e⟩ := s.blow.isCartier.exists_stalk (t z)
      change ∃ b, ((s.C.comap s.f).comap t).stalk z = Ideal.span {b}
      rw [stalk_comap,e,Ideal.map_span,image_singleton]
      exact ⟨_,rfl⟩

/-- Principalization by an actual tower of smooth-centre blowups, keeping a
specified dense open on which the ideal is the unit ideal. -/
theorem principalize {B : Scheme.{0}} (π : B ⟶ Sp ℂ) [Smooth π] [CompactSpace B]
    (j : U ⟶ B) [IsOpenImmersion j] (hd : DenseRange j) (I : B.IdealSheafData)
    (unit : ∀ u, I.stalk (j u) = ⊤) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ B) (a : U ⟶ Z), Tower t ∧ Smooth (t ≫ π) ∧
      DenseRange a ∧ a ≫ t = j ∧ (I.comap t).IsCartier :=
  tower_of_run ((Scene.trivialBorder π).run False I) j hd unit
end Principalization

section RationalSection
variable {X Y B U : Scheme.{0}} {ι : Type} [Finite ι]

/-- Normalize in one projective chart, then clear denominators by a single
power, common to all homogeneous coordinates. -/
private theorem clear_coords [IsAffine X] {s : X.Raw} (hs : (1 : X.Line).Reg s)
    (f : (X.unitOpen s).toScheme ⟶ PSpace ι) (i : ι) (hi : ∀ x, f x ∈ PSpace.chart i) :
    ∃ (L : X.Line) (a : ι → X.Raw), (∀ j, L.Reg (a j)) ∧
      PSpace.HasCoords f (fun j ↦ (X.unitOpen s).ι.rawMap (a j)) := by
  let V := X.unitOpen s
  let M := f.lineMap (PSpace.O1 ι)
  let r := fun j ↦ f.rawMap (PSpace.X j)
  have hr : PSpace.HasCoords f r := PSpace.hasCoords_pull_X f
  have unit : IsUnit (r i) := Pi.isUnit_iff.mpr fun x ↦ (hr.mem_chart i x).mp (hi x)
  let u := unit.unit
  have hu : M.Reg u.val := (PSpace.reg_X i).pull f
  let t := fun j ↦ u⁻¹.val * r j
  have ext (j) : ∃ w : X.Raw, X.RegOn (X.unitOpen s) w ∧ V.ι.rawMap w = t j := by
    have ht : (V.ι.lineMap (1 : X.Line)).Reg (t j) := by
      rw [map_one]
      have hj : M.Reg (r j) := (PSpace.reg_X j).pull f
      simpa only [inv_mul_cancel] using hu.inv.mul hj
    obtain ⟨w,hw,ew⟩ := LineBundle.exists_of_reg_pull V.ι ht
    rw [V.range_ι] at hw
    exact ⟨w,hw.scheme,ew⟩
  choose w hw ew using ext
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr (fun j ↦ hs.eventually_extend_func (hw j))).exists
  choose a ha ea _ using hn
  refine ⟨_,a,ha,?_⟩
  have us : IsUnit (V.ι.rawMap s) := by
    refine Pi.isUnit_iff.mpr fun x ↦ ?_
    rw [Scheme.Hom.rawMap_apply,isUnit_map_iff]
    exact hs.mem_unitOpen.mp x.2
  have eq (j) : V.ι.rawMap (a j) = (V.ι.rawMap s)^n * t j := by
    rw [← ew,← map_pow,← map_mul]
    funext x
    rw [Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply,ea j (V.ι x) x.2,Pi.mul_apply,Pi.pow_apply]
  change PSpace.HasCoords f (fun j ↦ V.ι.rawMap (a j))
  simp_rw [eq]
  exact (hr.scale u⁻¹).scale (us.pow n).unit

/-- The coordinate ideal, not the zero locus as a reduced set, is
principalized. Incidence then gives the morphism on the whole tower. -/
private theorem resolve_coords [IsAffine X] (π : X ⟶ Sp ℂ) [Smooth π]
    {s : X.Raw} (hs : (1 : X.Line).Reg s) (hd : DenseRange (X.unitOpen s).ι)
    (f : (X.unitOpen s).toScheme ⟶ PSpace ι) (i : ι) (hi : ∀ x, f x ∈ PSpace.chart i) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X) (a : (X.unitOpen s).toScheme ⟶ Z) (g : Z ⟶ PSpace ι),
      Tower t ∧ Smooth (t ≫ π) ∧ DenseRange a ∧ a ≫ t = (X.unitOpen s).ι ∧ a ≫ g = f := by
  obtain ⟨L,w,hw,coord⟩ := clear_coords hs f i hi
  have eq : ∃ I : X.IdealSheafData, ∀ x, I.stalk x = Ideal.span (range fun j ↦ w j x) := by
    choose I hI using fun j ↦ exists_ideal_line (hw j)
    refine ⟨⨆ j, I j, fun x ↦ ?_⟩
    simp only [stalk_iSup,hI]
    exact Submodule.span_range_eq_iSup.symm
  obtain ⟨I,hI⟩ := eq
  let V := X.unitOpen s
  have unit (x : V.toScheme) : I.stalk (V.ι x) = ⊤ := by
    obtain ⟨j,hj⟩ := coord.exists_isUnit x
    rw [Scheme.Hom.rawMap_apply,isUnit_map_iff] at hj
    rw [hI]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j,rfl⟩) hj
  obtain ⟨Z,t,a,ht,sm,da,ea,ct⟩ := principalize π V.ι hd I unit
  obtain ⟨g,hg,_⟩ := PSpace.exists_incidence ct (fun j ↦ (hw j).pull t) (stalk_comap_span hI t)
  refine ⟨Z,t,a,g,ht,sm,da,ea,?_⟩
  have hc : PSpace.Incidence (a ≫ g) (fun j ↦ (a ≫ t).rawMap (w j)) := by
    rw [Scheme.Hom.comp_rawMap]
    exact hg.comp a
  rw [ea] at hc
  exact (hc.hasCoords coord.exists_isUnit).unique coord

/-- A projective map admitting a lift on a nonempty open of a smooth
irreducible affine test scheme admits a lift after smooth-centre blowups.
The projective source and the base of the projective map can be singular. -/
theorem resolve_projective_section [IsAffine X] [IrreducibleSpace X]
    (π : X ⟶ Sp ℂ) [Smooth π] (b : X ⟶ B) (p : Y ⟶ B) [IsProjective p]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U] (v : U ⟶ Y) (sq : v ≫ p = j ≫ b) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X) (d : Z ⟶ Y),
      Tower t ∧ Smooth (t ≫ π) ∧ d ≫ p = t ≫ b := by
  obtain ⟨ι,_,g,emb⟩ := IsProjective.embedding (f := p)
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨i,hi⟩ := PSpace.exists_mem_chart ((v ≫ g) u)
  let W : X.Opens := ⟨j '' ((v ≫ g) ⁻¹' (PSpace.chart i : Set _)),
    j.isOpenEmbedding.isOpenMap _ ((PSpace.chart i).isOpen.preimage (v ≫ g).continuous)⟩
  have hu : j u ∈ W := ⟨u,hi,rfl⟩
  obtain ⟨h,hs,hx⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := W) ⟨j u,hu⟩ trivial
  let s := X.rawOf ⊤ h
  let V := X.unitOpen s
  have eqV : V = X.basicOpen h := X.unitOpen_rawOf _ _
  have sub : V ≤ W := eqV.le.trans hs
  have hd : DenseRange V.ι := by
    rw [DenseRange,V.range_ι]
    exact V.isOpen.dense ⟨j u,by rw [eqV]; exact hx⟩
  have inc : range V.ι ⊆ range j := by
    rw [V.range_ι]
    intro x hx
    obtain ⟨z,_,ez⟩ := sub hx
    exact ⟨z,ez⟩
  let k := IsOpenImmersion.lift j V.ι inc
  have ek : k ≫ j = V.ι := IsOpenImmersion.lift_fac ..
  have hc (x : V.toScheme) : (k ≫ v ≫ g) x ∈ PSpace.chart i := by
    obtain ⟨z,hz,ez⟩ := sub (show V.ι x ∈ V from x.2)
    have ekx : k x = z := j.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply,ek,ez])
    rw [Scheme.Hom.comp_apply,ekx]
    exact hz
  have reg : (1 : X.Line).Reg s := fun x ↦ (X.regOn_rawOf ⊤ h).line (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨Z,t,a,g',ht,sm,da,ea,eg⟩ := resolve_coords π reg hd (k ≫ v ≫ g) i hc
  let e := prod.lift p g
  let q := prod.lift (t ≫ b) g'
  have tri : a ≫ q = (k ≫ v) ≫ e := by
    apply prod.hom_ext
    · simp only [q,e,Category.assoc,prod.lift_fst,sq]
      rw [← Category.assoc,ea,← Category.assoc,ek]
    · simp only [q,e,Category.assoc,prod.lift_snd,eg]
  have := Smooth.isReduced (t ≫ π)
  have : IsDominant a := ⟨da⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant a
  have le : e.ker ≤ q.ker := by
    have hker := (k ≫ v).le_ker_comp e
    rw [← tri,Scheme.Hom.ker_comp,a.ker_eq_bot,Scheme.IdealSheafData.map_bot] at hker
    exact hker
  refine ⟨Z,t,IsClosedImmersion.lift e q le,ht,sm,?_⟩
  have h := congrArg (fun m ↦ m ≫ prod.fst) (IsClosedImmersion.lift_fac e q le)
  simpa only [e,q,Category.assoc,prod.lift_fst] using h
end RationalSection

section Descent
open private pointFibre from ResolutionLoops
open private test_neighbourhood from ResolutionTest
open OAI.NumberTheory.Transcendence.MumfordTate.H
variable {X Y B I : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} {s : (Sp ℂ).pt ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]

/-- Lift germs on a tower suffice for local horizontal representatives on
its smooth base. The loop assertion used here is injectivity into the base,
not simple connectivity of the composite fibres. -/
theorem Tower.descend_lifts [Smooth π] [Smooth ρ] [IsSeparated ρ]
    {t : Y ⟶ X} (ht : Tower t) (wt : t ≫ π = ρ) {obs : π.An s → Set (Flag M)}
    (hm : Prescribed.Translates G M) (hl : Prescribed.Lifts G (obs ∘ t.an wt)) :
    Prescribed.Lifts G obs := by
  have := ht.proper
  have := ht.surjective
  obtain ⟨conn,inj⟩ := ht.comparison wt s
  intro x
  obtain ⟨z,hz⟩ := (conn x).nonempty
  have loops : VanishingLoops (t.an wt ⁻¹' {x}) :=
    vanishing_of_injective (⟨t.an wt,t.continuous_an wt⟩ : C(ρ.An s,π.An s)) ⟨z,hz⟩ (inj z)
  have := fibre_lpc t x.val
  have := (pointFibre t wt x).symm.locallyPathConnectedSpace
  have lifted := Prescribed.continue_fibre hm hl
    ((t.isProperMap_an wt).isCompact_preimage isCompact_singleton) (conn x) loops
  obtain ⟨U,ho,hu,L,_,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots wt
    (obs := obs) (S := {x}) conn lifted
  refine ⟨U,ho,hu (mem_singleton x),L,?_,proj⟩
  intro y hy
  obtain ⟨c,hc⟩ := (π.smoothAt y.val.support).hasDim_an (x := y)
  exact ⟨_,c,hc,hor c.symm (c y) (c.symm_regAt (c.map_source hc)) (by rwa [c.left_inv hc])⟩

omit [FiniteDimensional ℂ V] [Countable G] in
/-- Move the chart, not just its value, across the open embedding. -/
private theorem lifts_of_open_cover {obs : π.An s → Set (Flag M)}
    (h : ∀ x : π.An s, ∃ A : X.Opens, x.val.support ∈ A ∧
      Prescribed.Lifts G (obs ∘ A.ι.an (π' := π) rfl)) : Prescribed.Lifts G obs := by
  intro x
  obtain ⟨A,hx,hA⟩ := h x
  let b := A.ι.an (π' := π) (s := s) rfl
  have hb : x ∈ range b := by
    unfold b
    rw [A.ι.range_an_support,A.range_ι]
    exact hx
  obtain ⟨z,rfl⟩ := hb
  have : Nonempty ((A.ι ≫ π).An s) := ⟨z⟩
  let d := A.ι.anOpenChart (π' := π) (s := s) rfl
  have left (w) : d.symm (d w) = w := d.left_inv (show w ∈ d.source from mem_univ w)
  obtain ⟨U,ho,hz,L,hor,proj⟩ := hA z
  refine ⟨b '' U,(A.ι.isOpenEmbedding_an rfl).isOpenMap _ ho,mem_image_of_mem b hz,
    L ∘ d.symm,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨m,c,hc,hl⟩ := hor w hw
    refine ⟨m,d.symm.trans c,⟨d.map_source (show w ∈ d.source from mem_univ w),?_⟩,?_⟩
    · change d.symm (d w) ∈ c.source
      rwa [left]
    · change Horizontal (fun t ↦ (L (d.symm (d (c.symm t)))).fil) (c (d.symm (d w)))
      simp_rw [left]
      exact hl
  · rintro _ ⟨w,hw,rfl⟩
    change MulAction.orbit G (L (d.symm (d w))) = obs (b w)
    rw [left]
    exact proj w hw

/-- A dense open section of a projective morphism suffices for descent to a
smooth complex base. No hypothesis on the topology of the projective fibres,
or on stabilizers of the observed orbit, is needed. -/
theorem lifts_of_projective_section [Smooth π] (p : Y ⟶ X) [IsProjective p]
    (wp : p ≫ π = ρ) (i : I ⟶ X) [IsOpenImmersion i] (hd : DenseRange i)
    (v : I ⟶ Y) (ev : v ≫ p = i) {obs : π.An s → Set (Flag M)}
    (hm : Prescribed.Translates G M) (hl : Prescribed.Lifts G (obs ∘ p.an wp)) :
    Prescribed.Lifts G obs := by
  apply lifts_of_open_cover
  intro x
  obtain ⟨A,hx,_,af,irr⟩ := test_neighbourhood π x.val.support
    (show x.val.support ∈ (⊤ : X.Opens) from trivial)
  refine ⟨A,hx,?_⟩
  let U := A.ι ⁻¹ᵁ i.opensRange
  have : Nonempty U.toScheme := by
    obtain ⟨y,hy⟩ := ((show Dense (range i) from hd).preimage A.ι.isOpenMap).nonempty
    exact ⟨⟨y,hy⟩⟩
  have sub : range (U.ι ≫ A.ι) ⊆ range i := by
    rintro _ ⟨y,rfl⟩
    exact y.2
  let k := IsOpenImmersion.lift i (U.ι ≫ A.ι) sub
  have ek : (k ≫ v) ≫ p = U.ι ≫ A.ι := by
    rw [Category.assoc,ev]
    exact IsOpenImmersion.lift_fac ..
  obtain ⟨Z,t,d,ht,sm,sq⟩ := resolve_projective_section (A.ι ≫ π) A.ι p U.ι (k ≫ v) ek
  have := ht.proper
  have : IsQuasiProjective (A.ι ≫ π) := IsQuasiProjective.of_affine _
  have := IsQuasiProjective.isSeparated (A.ι ≫ π)
  have wd : d ≫ ρ = t ≫ A.ι ≫ π := by rw [← wp,← Category.assoc,sq,Category.assoc]
  have comm : A.ι.an (s := s) (π' := π) rfl ∘ t.an rfl = p.an wp ∘ d.an wd := by
    funext z
    apply Subtype.ext
    change A.ι.pt (t.pt z.val) = p.pt (d.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,sq]
  apply ht.descend_lifts (π := A.ι ≫ π) rfl hm
  rw [Function.comp_assoc,comm,← Function.comp_assoc]
  exact Prescribed.Lifts.pull d wd hl
end Descent
end FibreModification

namespace Isolated
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Positive.Active Positive.PathGeneration Positive.ResolutionFinite Positive.ResolutionArrows
open Positive.OrderComparison Positive.Resolved
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
open private horizontal_plot from ResolutionTest
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

/-- Return to the original domain-valued condition, with the Griffiths test
on a whole chart neighbourhood and with the very same real subgroup. -/
theorem pure_of_flags {X : Scheme.{0}} {π : X ⟶ Sp ℂ}
    {obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b)}
    (hl : letI := D.flagAction b Γ hΓ
          Prescribed.Lifts Γ (fun y ↦ Subtype.val '' obs y)) :
    Pure.AfterResolution D b Γ hΓ obs := by
  let := D.domainAction b Γ hΓ
  intro x
  obtain ⟨H⟩ := NodeCharts.representative (obs := obs) (hΓ := hΓ) hl x
  obtain ⟨n,c,hc,_⟩ := H.hor x H.mem
  refine ⟨n,c,hc,H.F ∘ c.symm,?_⟩
  have hd := c.symm_regAt (c.map_source hc)
  have hu : c.symm (c x) ∈ H.U := by rw [c.left_inv hc]; exact H.mem
  filter_upwards [hd.eventually,hd.continuousAt.eventually (H.op.eventually_mem hu)] with z hz hm
  have hol : HolAt (H.F ∘ c.symm) z := (H.hol _ hm).comp hz
  refine ⟨hol,(horizontal_iff_griffiths (F := fun w ↦ (H.F (c.symm w)).val)
    hol.subtype_val).mp ?_,H.proj _ hm⟩
  obtain ⟨_,d,hd',hor⟩ := H.hor _ hm
  exact horizontal_plot (G := fun y ↦ (H.F y).val) (φ := c.symm) hz d hd' hor

/-- Transfer to the fixed resolution of the *entire* smooth locus. Neither
isolated singularities, finite period fibres, nor continuation at bad centres
is required here. The section is the given open of the common model. -/
theorem Comparison.transfer_pure {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)
    [Countable Γ] (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ C.p.an C.hp.over) := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have := C.right.projective
  apply pure_of_flags
  exact FibreModification.lifts_of_projective_section C.b C.right.over C.l C.dense C.T.j
    C.right.comm hm (C.pure_common hl).flags

/-- The same conclusion as `isolated_nodes_global` for an arbitrary given
resolution, without `StableOff` or `ContinuesOff`. A single comparison works
simultaneously for all the finite reduced nodes and their arrows. -/
theorem isolated_nodes_global_of_modification [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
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
  obtain ⟨C⟩ := compare_exists hr hi
  exact ⟨C,isolated_nodes_on_smooth_locus C.hp dim hf ha (C.transfer_pure hl)⟩
end Isolated

#print axioms FibreModification.principalize
#print axioms FibreModification.resolve_projective_section
#print axioms FibreModification.Tower.descend_lifts
#print axioms FibreModification.lifts_of_projective_section
#print axioms Isolated.pure_of_flags
#print axioms Isolated.Comparison.transfer_pure
#print axioms Isolated.isolated_nodes_global_of_modification
end Positive.TheoremSix
end

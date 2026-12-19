import SixIsolatedTransfer
import WholeCurveWindow

/-!
# §6.1. Comparing completions of the actual normalization window

Throughout a change of completion the open, its return representation and
its loops are fixed. The reduced inverse image of a tested boundary need not
be the entire new tested boundary. We prove the inclusion needed by the
logarithmic Jacobian, including over crossings and exceptional primes.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Filter Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.PeriodFrames Q478.Hodge
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.Resolved Positive.OrderComparison Positive.Active.LogPullback
open Positive.PathGeneration.LocalSystem
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  FinitePatch.irr FinitePatch.sm FinitePatch.qp

namespace Positive.Active.WindowCompletion
open Scheme.IdealSheafData
variable {O : SchFT ℂ} {X Y : WindowCompletion O} (q : X.T ⟶ Y.T)

/-- No new points over the interior, even if the morphism is given only by
its triangle on the open. -/
theorem over_open (sq : X.j ≫ q = Y.j) :
    q.hom ⁻¹' range Y.j.hom = range X.j.hom := by
  have : IsProper (q.hom ≫ Y.T.π) := by rw [q.over]; exact IsProjective.isProper _
  have : IsProper q.hom := .of_comp _ Y.T.π
  exact proper_range X.j.hom (𝟙 O.X) Y.j.hom q.hom X.dense
    ((congrArg SFT.Hom.hom sq).trans (Category.id_comp _).symm)

/-- A locally principal closed subspace supported in the boundary is
Cartier, and its reduced support is an actual subfamily of the SNC pair.
This works also for a nonreduced pullback or a hyperplane at infinity. -/
theorem snc_of_principal {C : SchFT ℂ} (W : WindowCompletion C)
    (K : W.T.X.IdealSheafData) (h : ∀ x, ∃ t, K.stalk x = Ideal.span {t})
    (outside : (K.support : Set W.T.X) ⊆ (range W.j.hom)ᶜ) :
    SNC W.T.π (K.support : Set W.T.X) := by
  have := LocallyOfFiniteType.isLocallyNoetherian W.T.π
  let A := W.tori
  have hc : K.IsCartier := by
    refine isCartier_of_support A.hs.isCartier ?_ ?_
    · intro z hz
      exact mem_iUnion.mpr ((A.support z).mp (outside hz))
    · exact fun z ↦ ⟨_,(h z).choose_spec⟩
  let s := {i | (A.I i).support ≤ K.support}
  suffices eq : (K.support : Set W.T.X) = A.divisor s by rw [eq]; exact A.crossings s
  ext x
  constructor
  · intro hx
    obtain ⟨y,hxy,hy⟩ := Scheme.IdealSheafData.exists_maximal_ge (show x ∈ K.support from hx)
    obtain ⟨k,hk⟩ := (A.support y).mp (outside hy.1)
    have lab := A.hs.cartierLabels A.irred
    have eq := lab.eq_of_mem (hc.coheight hy) hk
    refine ⟨⟨k,?_⟩,(show y ⤳ x from hxy).mem_closed (A.I k).support.isClosed hk⟩
    intro z hz
    have hy' := hy.1
    rw [eq] at hy'
    exact ((lab.generic k).specializes hz).mem_closed K.support.isClosed hy'
  · rintro ⟨k,hk⟩
    exact k.property hk

/-- The scheme-theoretic pullback may have multiplicities; we use only its
support. The map need not be birational, finite or even dominant. -/
theorem inverse_snc_of_off {C : SchFT ℂ} (W : WindowCompletion C) (g : W.T ⟶ Y.T)
    {D : Set Y.T.X} (hd : NC Y.T.π D) (outside : g.hom ⁻¹' D ⊆ (range W.j.hom)ᶜ) :
    SNC W.T.π (g.hom ⁻¹' D) := by
  let K := (boundaryIdeal D).comap g.hom
  have eq : g.hom ⁻¹' D = (K.support : Set W.T.X) := by
    ext z
    unfold K
    rw [support_comap]
    exact (mem_support_boundaryIdeal hd.isClosed).symm
  rw [eq] at outside ⊢
  exact W.snc_of_principal K (fun z ↦ ⟨_,((cuts_boundary hd.isCartier).comap g.hom).stalk z⟩) outside

/-- For a singular target only the equation of infinity is needed, not
smoothness, normality or a crossings condition on that target. -/
theorem snc_at_infinity {C T : SchFT ℂ} (W : WindowCompletion C) (g : W.T ⟶ T)
    {U : Set T.X} {L : T.X.Line} {t : T.X.Raw} (ht : L.Reg t)
    (unit : ∀ x, IsUnit (t x) ↔ x ∈ U) (inside : range W.j.hom ⊆ g.hom ⁻¹' U) :
    SNC W.T.π (g.hom ⁻¹' U)ᶜ := by
  obtain ⟨K,hK⟩ := exists_ideal_line (ht.pull g.hom)
  have eq : (g.hom ⁻¹' U)ᶜ = (K.support : Set W.T.X) := by
    ext x
    change g.hom x ∉ U ↔ x ∈ K.support
    rw [mem_support_iff_stalk_ne_top,hK,Ne,Ideal.span_singleton_eq_top,
      Scheme.Hom.rawMap_apply,isUnit_map_iff,unit]
  rw [eq]
  apply W.snc_of_principal K (fun z ↦ ⟨_,hK z⟩)
  rw [← eq]
  exact compl_subset_compl.mpr inside

theorem inverse_snc (sq : X.j ≫ q = Y.j) {D : Set Y.T.X} (hd : NC Y.T.π D)
    (off : D ⊆ (range Y.j.hom)ᶜ) : SNC X.T.π (q.hom ⁻¹' D) := by
  apply X.inverse_snc_of_off (Y := Y) q hd
  rw [← over_open q sq]
  exact preimage_mono off

/-- Extend a specified map to a projective model while dominating a given
completion. The open is not shrunk. In particular the target can itself be
another completion, or a singular projective model. -/
theorem extend_over [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    (Y : WindowCompletion O) {T : SchFT ℂ} [IsProjective T.π] (g : O ⟶ T) :
    ∃ (X : WindowCompletion O) (q : X.T ⟶ Y.T) (a : X.T ⟶ T),
      X.j ≫ q = Y.j ∧ X.j ≫ a = g ∧ q.hom ⁻¹' range Y.j.hom = range X.j.hom := by
  let p := pullback.fst Y.T.π T.π
  let r := pullback.snd Y.T.π T.π
  have ep : p ≫ Y.T.π = r ≫ T.π := pullback.condition
  have : IsProjective (p ≫ Y.T.π) := IsProjective.comp _ _
  have : IsSFT (p ≫ Y.T.π) := by infer_instance
  let V : SchFT ℂ := ⟨_,p ≫ Y.T.π⟩
  have : IsProjective V.π := inferInstanceAs (IsProjective (p ≫ Y.T.π))
  let v := pullback.lift Y.j.hom g.hom (Y.j.over.trans g.over.symm)
  have vp : v ≫ p = Y.j.hom := pullback.lift_fst ..
  have vr : v ≫ r = g.hom := pullback.lift_snd ..
  let u : O ⟶ V := ⟨v,by change v ≫ p ≫ Y.T.π = _; rw [← Category.assoc,vp,Y.j.over]⟩
  obtain ⟨Z,w,m,eq,hw,hz,hi,hs,hp,_,hb⟩ := relative_pair u
  let X : WindowCompletion O := ⟨Z,w,hz,hb⟩
  let q : X.T ⟶ Y.T := ⟨m.hom ≫ p,(Category.assoc ..).trans m.over⟩
  let a : X.T ⟶ T := ⟨m.hom ≫ r,by rw [Category.assoc,← ep]; exact m.over⟩
  have wm : w.hom ≫ m.hom = v := congrArg SFT.Hom.hom eq
  have sq : X.j ≫ q = Y.j := by
    apply SFT.Hom.ext
    change w.hom ≫ m.hom ≫ p = _
    rw [← Category.assoc,wm,vp]
  refine ⟨X,q,a,sq,?_,over_open q sq⟩
  apply SFT.Hom.ext
  change w.hom ≫ m.hom ≫ r = _
  rw [← Category.assoc,wm,vr]

/-- Compare two different compactifications of the same intermediate
scheme. On a common smooth source the maps agree over that scheme: the
comparison on the dense open extends by separatedness. The intermediate
scheme need not itself be smooth, proper or integral. -/
theorem over_model_subset {N T T' : SchFT ℂ} (u : O ⟶ N) (j : N ⟶ T)
    [IsOpenImmersion j.hom] (j' : N ⟶ T') (a : X.T ⟶ T) (b : X.T ⟶ T')
    (ha : X.j ≫ a = u ≫ j) (hb : X.j ≫ b = u ≫ j') :
    a.hom ⁻¹' range j.hom ⊆ b.hom ⁻¹' range j'.hom := by
  let U := a.hom ⁻¹ᵁ j.hom.opensRange
  have sub : range X.j.hom ⊆ range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    change a.hom (X.j.hom x) ∈ range j.hom
    rw [← Scheme.Hom.comp_apply,show X.j.hom ≫ a.hom = u.hom ≫ j.hom from
      congrArg SFT.Hom.hom ha]
    exact mem_range_self (u.hom x)
  let v := IsOpenImmersion.lift U.ι X.j.hom sub
  have hv : v ≫ U.ι = X.j.hom := IsOpenImmersion.lift_fac ..
  have : IsDominant (v ≫ U.ι) := by rw [hv]; exact ⟨X.dense⟩
  have := IsDominant.of_comp_of_isOpenImmersion v U.ι
  have := isReduced_of_isOpenImmersion U.ι
  have inside : range (U.ι ≫ a.hom) ⊆ range j.hom := by
    rintro _ ⟨x,rfl⟩; exact x.property
  let t := IsOpenImmersion.lift j.hom (U.ι ≫ a.hom) inside
  have ht : t ≫ j.hom = U.ι ≫ a.hom := IsOpenImmersion.lift_fac ..
  have vt : v ≫ t = u.hom := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc,ht,← Category.assoc,hv]
    exact congrArg SFT.Hom.hom ha
  have eq : U.ι ≫ b.hom = t ≫ j'.hom := by
    apply ext_of_isDominant_of_isSeparated T'.π _ v
    · rw [← Category.assoc,hv,← Category.assoc,vt]
      exact congrArg SFT.Hom.hom hb
    · rw [Category.assoc,b.over,Category.assoc,j'.over,← j.over,← Category.assoc,ht,
        Category.assoc,a.over]
  intro x hx
  refine ⟨t ⟨x,hx⟩,?_⟩
  change (t ≫ j'.hom) ⟨x,hx⟩ = _
  rw [← eq]; rfl

/-- For the *full* transform one can descend as well as pull back bigness.
The proper birational resolution and SNC upstairs are both constructed. -/
theorem big_inverse_iff (sq : X.j ≫ q = Y.j) {D : Set Y.T.X} (hd : NC Y.T.π D)
    (off : D ⊆ (range Y.j.hom)ᶜ) :
    Big (logCanonical X.T.π (q.hom ⁻¹' D)) ↔ Big (logCanonical Y.T.π D) := by
  have : IsDominant X.j.hom := ⟨X.dense⟩
  have : IsDominant Y.j.hom := ⟨Y.dense⟩
  have : IsSeparated (q.hom ≫ Y.T.π) := by rw [q.over]; infer_instance
  have := IsSeparated.of_comp q.hom Y.T.π
  have hq : Resolves Y.T.π D q.hom := by
    refine ⟨X.integral,by rw [q.over]; infer_instance, Birat.of_dominant_section
      (show X.j.hom ≫ q.hom = Y.j.hom from congrArg SFT.Hom.hom sq),?_⟩
    rw [q.over]
    exact inverse_snc q sq hd off
  simpa only [q.over] using canonicalSpec.big_resolves_iff hd hq

/-- Both the smooth source and the compactification of `N` may change.
Only the map `u` on the given window is held fixed. In particular the
boundary here is not the complement of the smaller window `O`. -/
theorem big_infinity_iff [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    {N T T' : SchFT ℂ} (u : O ⟶ N) (j : N ⟶ T) (j' : N ⟶ T')
    [IsOpenImmersion j.hom] [IsOpenImmersion j'.hom] (a : X.T ⟶ T) (b : Y.T ⟶ T')
    (ha : X.j ≫ a = u ≫ j) (hb : Y.j ≫ b = u ≫ j')
    (hx : SNC X.T.π (a.hom ⁻¹' range j.hom)ᶜ) (hy : SNC Y.T.π (b.hom ⁻¹' range j'.hom)ᶜ) :
    Big (logCanonical X.T.π (a.hom ⁻¹' range j.hom)ᶜ) ↔
      Big (logCanonical Y.T.π (b.hom ⁻¹' range j'.hom)ᶜ) := by
  have sub {C L : SchFT ℂ} (W : WindowCompletion O) (v : O ⟶ C) (i : C ⟶ L)
      (g : W.T ⟶ L) (e : W.j ≫ g = v ≫ i) : (g.hom ⁻¹' range i.hom)ᶜ ⊆ (range W.j.hom)ᶜ := by
    apply compl_subset_compl.mpr
    rintro _ ⟨x,rfl⟩
    rw [mem_preimage,← Scheme.Hom.comp_apply,show W.j.hom ≫ g.hom = v.hom ≫ i.hom from
      congrArg SFT.Hom.hom e]
    exact mem_range_self (v.hom x)
  obtain ⟨W,f,g,hf,hg,-⟩ := X.extend_over Y.j
  have ef : W.j ≫ f ≫ a = u ≫ j := by rw [← Category.assoc,hf,ha]
  have eg : W.j ≫ g ≫ b = u ≫ j' := by rw [← Category.assoc,hg,hb]
  have eq := Subset.antisymm (over_model_subset u j j' _ _ ef eg)
    (over_model_subset u j' j _ _ eg ef)
  rw [← big_inverse_iff f hf hx.nc (sub X u j a ha),
    ← big_inverse_iff g hg hy.nc (sub Y u j' b hb)]
  change Big (logCanonical W.T.π ((f ≫ a).hom ⁻¹' range j.hom)ᶜ) ↔
    Big (logCanonical W.T.π ((g ≫ b).hom ⁻¹' range j'.hom)ᶜ)
  rw [eq]

/-- The atlas need not be irreducible. The graph is birational to its
*scheme-theoretic image*, not to the union of all components of `T`. -/
theorem birat_to_image {T : SchFT ℂ} (a : X.T ⟶ T)
    (ho : IsOpenImmersion (X.j.hom ≫ a.hom)) : Birat a.hom.toImage := by
  have : IsProper (a.hom ≫ T.π) := by rw [a.over]; exact IsProjective.isProper _
  have := IsProper.of_comp a.hom T.π
  have : IsSeparated (a.hom.toImage ≫ a.hom.imageι) := by
    rw [Scheme.Hom.toImage_imageι]; infer_instance
  have := IsSeparated.of_comp a.hom.toImage a.hom.imageι
  have : IsDominant X.j.hom := ⟨X.dense⟩
  let w := X.j.hom ≫ a.hom
  have sq : IsPullback (𝟙 O.X) (X.j.hom ≫ a.hom.toImage) w a.hom.imageι := by
    apply IsPullback.of_horiz_isIso_mono
    constructor
    rw [Category.id_comp, Category.assoc, Scheme.Hom.toImage_imageι]
  have : IsOpenImmersion (X.j.hom ≫ a.hom.toImage) :=
    IsOpenImmersion.of_isPullback sq inferInstance
  exact Birat.of_dominant_section (i := X.j.hom) (j := X.j.hom ≫ a.hom.toImage) rfl

/-- A graph with the reduced inverse image of an ambient boundary resolves
its own projective image with that boundary, in the log-general-type API. -/
theorem resolves_to_image {T : SchFT ℂ} (a : X.T ⟶ T)
    (ho : IsOpenImmersion (X.j.hom ≫ a.hom)) {D : Set T.X}
    (hs : SNC X.T.π (a.hom ⁻¹' D)) :
    Resolves (a.hom.imageι ≫ T.π) (a.hom.imageι ⁻¹' D) a.hom.toImage := by
  have eq : a.hom.toImage ≫ a.hom.imageι ≫ T.π = X.T.π := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, a.over]
  refine ⟨X.integral,by rw [eq]; infer_instance,birat_to_image a ho,?_⟩
  rw [eq]
  change SNC X.T.π ((a.hom.toImage ≫ a.hom.imageι) ⁻¹' D)
  rwa [Scheme.Hom.toImage_imageι]

/-- The test is independent of the resolution of the possibly singular
closed image. This is for an actual total inverse image, not an assertion
that a maximal tested divisor is invariant under arbitrary blowups. -/
theorem logGeneral_to_image_iff {T : SchFT ℂ} (a : X.T ⟶ T)
    (ho : IsOpenImmersion (X.j.hom ≫ a.hom)) {D : Set T.X}
    (hs : SNC X.T.π (a.hom ⁻¹' D)) :
    LogGeneral (a.hom.imageι ≫ T.π) (a.hom.imageι ⁻¹' D) ↔
      Big (logCanonical X.T.π (a.hom ⁻¹' D)) := by
  rw [canonicalSpec.logGeneral_iff (resolves_to_image a ho hs), ← Category.assoc,
    Scheme.Hom.toImage_imageι, a.over]
  change Big (logCanonical X.T.π ((a.hom.toImage ≫ a.hom.imageι) ⁻¹' D)) ↔ _
  rw [Scheme.Hom.toImage_imageι]

/-- On an integral target a nonempty open window meets the generic point,
so the graph resolves the given target itself, not only a closed image. -/
theorem resolves_of_open {T : SchFT ℂ} [IsIntegral T.X] (a : X.T ⟶ T)
    (ho : IsOpenImmersion (X.j.hom ≫ a.hom)) {D : Set T.X} (hs : SNC X.T.π (a.hom ⁻¹' D)) :
    Resolves T.π D a.hom := by
  have : IsDominant X.j.hom := ⟨X.dense⟩
  have : Nonempty O.X := by
    by_contra! hem
    have h := X.dense.closure_range
    rw [Set.range_eq_empty,closure_empty] at h
    exact Set.empty_ne_univ h
  have : IsDominant (X.j.hom ≫ a.hom) :=
    ⟨(X.j.hom ≫ a.hom).isOpenEmbedding.isOpen_range.dense (range_nonempty _)⟩
  have : IsSeparated (a.hom ≫ T.π) := by rw [a.over]; infer_instance
  have := IsSeparated.of_comp a.hom T.π
  refine ⟨X.integral,by rw [a.over]; infer_instance,
    Birat.of_dominant_section (i := X.j.hom) (j := X.j.hom ≫ a.hom) rfl,?_⟩
  rwa [a.over]

/-- Finiteness holds also after composing with a map to another completion:
only injectivity on the dense window, not finiteness of that map, is used. -/
theorem finite_of_open_curve {T : SchFT ℂ} (g : X.T ⟶ T)
    (ho : IsOpenImmersion (X.j.hom ≫ g.hom)) (hd : topologicalKrullDim X.T.X = 1) :
    IsFinite g.hom ∧ (range X.j.hom)ᶜ.Finite := by
  have := QuasiCompact.compactSpace_of_compactSpace X.T.π
  have := LocallyOfFiniteType.isLocallyNoetherian X.T.π
  have fin := Modification.finite_complement hd.le X.j.hom.isOpenEmbedding.isOpen_range X.dense
  have : IsProper (g.hom ≫ T.π) := by rw [g.over]; exact IsProjective.isProper _
  have := IsProper.of_comp g.hom T.π
  have : LocallyQuasiFinite g.hom := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro x
    have one : (g.hom ⁻¹' {x} ∩ range X.j.hom).Subsingleton := by
      rintro _ ⟨hy,c,rfl⟩ _ ⟨hz,d,rfl⟩
      apply congrArg X.j.hom
      apply (X.j.hom ≫ g.hom).isOpenEmbedding.injective
      exact (show g.hom (X.j.hom c) = x from hy).trans (show g.hom (X.j.hom d) = x from hz).symm
    refine (fin.union one.finite).subset fun y hy ↦ ?_
    by_cases mem : y ∈ range X.j.hom
    · exact Or.inr ⟨hy,mem⟩
    · exact Or.inl mem
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _,fin⟩

open OAI.NumberTheory.Vojta.Geometry.Numerical

/-- An exact numerical test on the smooth curve, including the direction
from bigness. The degree counts just the reduced *actual* boundary. -/
theorem log_big_iff_degree (hd : topologicalKrullDim X.T.X = 1) {D : Set X.T.X}
    (hs : SNC X.T.π D) (hf : D.Finite) :
    Big (logCanonical X.T.π D) ↔ 0 < degree (canonical X.T.π) + (D.ncard : ℤ) := by
  have := IsProjective.isProper X.T.π
  have := QuasiCompact.compactSpace_of_compactSpace X.T.π
  have := quasiSeparatedSpace_of_quasiSeparated X.T.π
  rw [← CurvePeriod.boundary_degree X.T.π hd hs hf,← degree_mul X.T.π hd]
  refine ⟨fun hb ↦ ?_,CurvePeriod.big_of_degree X.T.π hd⟩
  obtain ⟨A,hA⟩ := IsProjective.exists_isVeryAmple X.T.π
  obtain ⟨n,hn,s,hreg,x,hx⟩ := (big_iff_exists_eff_div (ample_of_very hA).big).mp hb
  have he := degree_mul X.T.π hd (logCanonical X.T.π D ^ n / A) A
  rw [div_mul_cancel,Higgs.curve_degree_pow X.T.π hd,
    degree_eq_zeros X.T.π hd hreg (fun h ↦ hx.ne_zero (congrFun h x))] at he
  have hp : 0 < (n : ℤ) * degree (logCanonical X.T.π D) := by
    rw [he]; exact add_pos_of_nonneg_of_pos (Int.natCast_nonneg _) (degree_pos X.T.π hd hA)
  exact pos_of_mul_pos_right hp (Int.natCast_nonneg _)

end Positive.Active.WindowCompletion

namespace Positive.Active.FinitePatch
attribute [local instance] et fin inc
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} (P : FinitePatch J)

/-- Projective closure in a specified affine chart. Retain the coordinate
cutting out infinity, without requiring the atlas or its closure to be smooth. -/
theorem atlas_closure (J : ComplexAtlas R) [IsAffine R.U] :
    ∃ (T : SchFT ℂ) (i : J.obj ⟶ T), IsProjective T.π ∧ IsOpenImmersion i.hom ∧
      DenseRange i.hom ∧ ∃ (L : T.X.Line) (t : T.X.Raw), L.Reg t ∧
        ∀ x, IsUnit (t x) ↔ x ∈ range i.hom := by
  have : IsAffine J.obj.X := ‹IsAffine R.U›
  have : IsSFT J.obj.π := J.objFT
  obtain ⟨σ,_,w,hw,hc⟩ := exists_isClosedImmersion_affineSpace J.obj.π
  let := Fintype.ofFinite σ
  let ι := Fin (Fintype.card σ + 1)
  let k : ι := 0
  let e : {j // j ≠ k} ≃ σ := (finSuccAboveEquiv k).symm.trans (Fintype.equivFin σ).symm
  have : IsIso (AffineSpace.reindex e (Sp ℂ)) := by
    change IsIso ((AffineSpace.functor.mapIso e.toIso.op).app (Sp ℂ)).hom
    infer_instance
  let u := w ≫ AffineSpace.reindex e (Sp ℂ)
  let a := PSpace.ofAffine (Sp ℂ) k
  let g := u ≫ a
  let b : Sp ℂ ⨯ PSpace ι ⟶ Sp ℂ := prod.fst
  have gb : g ≫ b = J.obj.π := by
    simp only [g,u,a,b,Category.assoc,PSpace.ofAffine_fst,AffineSpace.reindex_over,hw]
  have := IsProjective.isQuasiProjective b
  have := IsQuasiProjective.locallyOfFiniteType b
  have : QuasiCompact b := IsQuasiProjective.quasiCompact
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := QuasiCompact.compactSpace_of_compactSpace b
  have : AlgebraicGeometry.IsNoetherian (Sp ℂ ⨯ PSpace ι) := {}
  have := g.isEmbedding.isInducing.noetherianSpace
  have := IsProjective.of_isClosedImmersion g.imageι
  have hp := IsProjective.comp g.imageι b
  have := IsProjective.isProper b
  have : IsSFT (g.imageι ≫ b) := by constructor
  let T : SchFT ℂ := ⟨_,g.imageι ≫ b⟩
  let i : J.obj ⟶ T := ⟨g.toImage,by
    change g.toImage ≫ g.imageι ≫ b = _
    rw [← Category.assoc,g.toImage_imageι,gb]⟩
  refine ⟨T,i,hp,inferInstanceAs (IsOpenImmersion g.toImage),g.toImage.denseRange,
    _,_,(PSpace.reg_relX (Sp ℂ) k).pull g.imageι,?_⟩
  intro x
  rw [Scheme.Hom.rawMap_apply,isUnit_map_iff,PSpace.isUnit_relX,← PSpace.opensRange_ofAffine]
  change g.imageι x ∈ range a ↔ x ∈ range g.toImage
  have cl : g.imageι x ∈ closure (a '' range u) := by
    refine g.toImage.denseRange.induction_on x (isClosed_closure.preimage g.imageι.continuous) ?_
    intro z
    rw [← Scheme.Hom.comp_apply,g.toImage_imageι]
    exact subset_closure ⟨_,mem_range_self z,rfl⟩
  constructor
  · rintro ⟨y,hy⟩
    have hm : y ∈ closure (range u) := by
      rw [a.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,mem_preimage,hy]
      exact cl
    rw [u.isClosedEmbedding.isClosed_range.closure_eq] at hm
    obtain ⟨z,rfl⟩ := hm
    refine ⟨z,g.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,g.toImage_imageι]
    exact hy
  · rintro ⟨z,rfl⟩
    rw [← Scheme.Hom.comp_apply,g.toImage_imageι]
    exact ⟨u z,rfl⟩

/-- A component of the finite patch has two maps, to the quotient and to
its atlas. There is no assumption that the second descends to the quotient. -/
structure Graph (Y : WindowCompletion P.O) {T : SchFT ℂ} (i : J.obj ⟶ T) where
  C : SchFT ℂ
  v : C ⟶ P.T
  [irr : IrreducibleSpace C.X]
  [op : IsOpenImmersion v.hom]
  [cl : IsClosedImmersion v.hom]
  [finite : IsFinite (v ≫ P.g).hom]
  [etale : Etale (v ≫ P.g).hom]
  X : WindowCompletion C
  d : X.T ⟶ Y.T
  a : X.T ⟶ T
  quotient : X.j ≫ d = (v ≫ P.g) ≫ Y.j
  atlas : X.j ≫ a = (v ≫ P.v) ≫ i

/-- Resolve the graph over any prescribed completion of the quotient,
through the component of any specified point of the original patch. -/
theorem graph_through (Y : WindowCompletion P.O) {T : SchFT ℂ} [IsProjective T.π]
    (i : J.obj ⟶ T) (x : P.T.X) : ∃ G : P.Graph Y i, x ∈ range G.v.hom := by
  obtain ⟨C,v,hir,ho,hcl,hfin,het,hx⟩ := SheetModel.component (π := P.g) x
  have : Smooth C.π := by rw [← (v ≫ P.g).over]; infer_instance
  obtain ⟨H,hH⟩ := IsQuasiProjective.exists_isAmple P.O.π
  have : IsQuasiProjective C.π := (hH.pull_affine (v ≫ P.g).hom).isQuasiProjective C.π
  obtain ⟨Z,w,m,eq,hw,hz,hi,hs,hp,_,hb⟩ := relative_pair ((v ≫ P.g) ≫ Y.j)
  let W : WindowCompletion C := ⟨Z,w,hz,hb⟩
  obtain ⟨X,q,a,sq,sa,-⟩ := W.extend_over ((v ≫ P.v) ≫ i)
  have ed : X.j ≫ q ≫ m = (v ≫ P.g) ≫ Y.j := by rw [← Category.assoc,sq]; exact eq
  exact ⟨⟨C,v,X,q ≫ m,a,ed,sa⟩,hx⟩

namespace Graph
attribute [local instance] op finite
variable {P} {Y : WindowCompletion P.O} {T : SchFT ℂ} {i : J.obj ⟶ T} (G : P.Graph Y i)

theorem cartesian : IsPullback (G.v ≫ P.g).hom G.X.j.hom Y.j.hom G.d.hom := by
  have : IsProper (G.d.hom ≫ Y.T.π) := by rw [G.d.over]; exact IsProjective.isProper _
  have : IsProper G.d.hom := .of_comp _ Y.T.π
  exact proper_square _ _ _ _ G.X.dense (congrArg SFT.Hom.hom G.quotient)

/-- No points have been added over the chosen component on the atlas side. -/
theorem over_component [IsOpenImmersion i.hom] :
    G.a.hom ⁻¹' range ((G.v ≫ P.v) ≫ i).hom = range G.X.j.hom := by
  have : IsOpenImmersion ((G.v ≫ P.v) ≫ i).hom := by
    change IsOpenImmersion ((G.v.hom ≫ P.v.hom) ≫ i.hom); infer_instance
  have : IsProper (G.a.hom ≫ T.π) := by rw [G.a.over]; exact IsProjective.isProper _
  have : IsProper G.a.hom := .of_comp _ T.π
  exact proper_range _ (𝟙 G.C.X) _ _ G.X.dense
    ((congrArg SFT.Hom.hom G.atlas).trans (Category.id_comp _).symm)

/-- A graph constructed over a closed part of an open model cannot pick up
points of another part of that model, even over the exceptional locus. -/
theorem over_part {N : SchFT ℂ} (v : J.obj ⟶ N) [IsClosedImmersion v.hom]
    (j : N ⟶ T) [IsOpenImmersion j.hom] (G : P.Graph Y (v ≫ j)) :
    G.a.hom ⁻¹' range j.hom = G.a.hom ⁻¹' range (v ≫ j).hom := by
  have cl (x : G.X.T.X) : G.a.hom x ∈ closure (j.hom '' range v.hom) := by
    refine G.X.dense.induction_on x (isClosed_closure.preimage G.a.hom.continuous) ?_
    intro c
    rw [← Scheme.Hom.comp_apply,show G.X.j.hom ≫ G.a.hom = ((G.v ≫ P.v) ≫ v ≫ j).hom from
      congrArg SFT.Hom.hom G.atlas]
    exact subset_closure ⟨_,mem_range_self ((G.v ≫ P.v).hom c),rfl⟩
  ext x
  constructor
  · rintro ⟨z,hz⟩
    have hm : z ∈ closure (range v.hom) := by
      rw [j.hom.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,mem_preimage,hz]
      exact cl x
    rw [v.hom.isClosedEmbedding.isClosed_range.closure_eq] at hm
    obtain ⟨y,rfl⟩ := hm
    exact ⟨y,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨v.hom z,hz⟩

/-- The graph does not lose any points of its defining open to infinity. -/
theorem inside_part {N : SchFT ℂ} (v : J.obj ⟶ N) (j : N ⟶ T)
    (G : P.Graph Y (v ≫ j)) : range G.X.j.hom ⊆ G.a.hom ⁻¹' range j.hom := by
  rintro _ ⟨x,rfl⟩
  rw [mem_preimage,← Scheme.Hom.comp_apply,show G.X.j.hom ≫ G.a.hom =
    ((G.v ≫ P.v) ≫ v ≫ j).hom from congrArg SFT.Hom.hom G.atlas]
  exact ⟨v.hom ((G.v ≫ P.v).hom x),rfl⟩

/-- The atlas projection really is a projective modification: the very same
smooth graph, with its full SNC complement, is a resolution in the OAI API.
The open need only be dense in the component under consideration. -/
theorem resolution [IsOpenImmersion i.hom] :
    ∃ (L : Resolution.Model G.C.π) (a : L.Y ⟶ T.X) (u : L.Y ≅ G.X.T.X),
      L.Resolves ((G.v ≫ P.v) ≫ i).hom T.π a ∧ L.j ≫ u.hom = G.X.j.hom ∧
        u.hom ≫ G.a.hom = a := by
  have : IsOpenImmersion ((G.v ≫ P.v) ≫ i).hom := by
    change IsOpenImmersion ((G.v.hom ≫ P.v.hom) ≫ i.hom); infer_instance
  have : IsProjective (G.a.hom ≫ T.π) := by rw [G.a.over]; infer_instance
  have hp := IsProjective.of_comp G.a.hom T.π
  have := IsProjective.isProper G.a.hom
  have := IsProjective.isQuasiProjective G.X.T.π
  let A := G.X.tori
  let L : Resolution.Model G.C.π := ⟨G.X.T.X,G.X.T.π,G.X.j.hom,G.X.j.over,G.X.dense,
    A.n,A.I,A.hs,A.irred,fun x ↦ by simpa using (not_congr (A.support x))⟩
  have eq : G.X.j.hom ≫ G.a.hom = ((G.v ≫ P.v) ≫ i).hom := congrArg SFT.Hom.hom G.atlas
  refine ⟨L,G.a.hom,Iso.refl _,⟨hp,fun _ ↦ G.X.proj,G.a.over,eq,G.over_component,?_⟩,
    Category.comp_id _,Category.id_comp _⟩
  exact (proper_square _ (𝟙 G.C.X) _ _ G.X.dense
    (eq.trans (Category.id_comp _).symm)).flip

/-- The open condition is only needed on the dense patch, not on any
larger ambient part through which it factors. -/
theorem open_on_window [IsOpenImmersion i.hom] : IsOpenImmersion (G.X.j.hom ≫ G.a.hom) := by
  rw [show G.X.j.hom ≫ G.a.hom = ((G.v ≫ P.v) ≫ i).hom from congrArg SFT.Hom.hom G.atlas]
  change IsOpenImmersion ((G.v.hom ≫ P.v.hom) ≫ i.hom); infer_instance

theorem birat_image [IsOpenImmersion i.hom] : Birat G.a.hom.toImage :=
  WindowCompletion.birat_to_image G.a G.open_on_window

theorem resolves_image [IsOpenImmersion i.hom] {D : Set T.X}
    (hs : SNC G.X.T.π (G.a.hom ⁻¹' D)) :
    Resolves (G.a.hom.imageι ≫ T.π) (G.a.hom.imageι ⁻¹' D) G.a.hom.toImage :=
  WindowCompletion.resolves_to_image G.a G.open_on_window hs

theorem logGeneral_image_iff [IsOpenImmersion i.hom] {D : Set T.X}
    (hs : SNC G.X.T.π (G.a.hom ⁻¹' D)) :
    LogGeneral (G.a.hom.imageι ≫ T.π) (G.a.hom.imageι ⁻¹' D) ↔
      Big (logCanonical G.X.T.π (G.a.hom ⁻¹' D)) :=
  WindowCompletion.logGeneral_to_image_iff G.a G.open_on_window hs

/-- Dimensions are determined by the finite étale quotient on the open,
not by the size or the dimension of the chosen projective ambient space. -/
theorem dim_eq : topologicalKrullDim G.X.T.X = topologicalKrullDim P.O.X := by
  have := G.etale
  have := G.irr
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  exact (Resolved.etale_dim G.X.j).symm.trans (Resolved.etale_dim (G.v ≫ P.g))

/-- There are no complete positive-dimensional components inside an affine
atlas. If a graph missed infinity, its image there would be proper and affine,
hence finite, contradicting the open immersion on the dense chart. -/
theorem infinity_nonempty [IsOpenImmersion i.hom] [IsAffine J.obj.X] :
    (G.a.hom ⁻¹' range i.hom)ᶜ.Nonempty := by
  by_contra hempty
  have sub : range G.a.hom ⊆ range i.hom := by
    rintro _ ⟨x,rfl⟩
    exact Classical.byContradiction fun hx ↦ hempty ⟨x,hx⟩
  let k := IsOpenImmersion.lift i.hom G.a.hom sub
  have hki : k ≫ i.hom = G.a.hom := IsOpenImmersion.lift_fac _ _ _
  have hk : k ≫ J.obj.π = G.X.T.π := by rw [← i.over,← Category.assoc,hki,G.a.over]
  have : IsSFT J.obj.π := J.objFT
  let u := k.imageι ≫ J.obj.π
  have hu : k.toImage ≫ u = G.X.T.π := by rw [← Category.assoc,k.toImage_imageι,hk]
  have : IsProper (k.toImage ≫ u) := by rw [hu]; exact IsProjective.isProper _
  have := IsProper.of_comp k.toImage u
  have : Surjective k.toImage := by
    constructor
    intro y
    change y ∈ range k.toImage
    rw [← k.toImage.isClosedMap.isClosed_range.closure_eq]
    exact k.toImage.denseRange y
  have := UniversallyClosed.of_comp_surjective k.toImage u
  have : IsProper u := (isProper_iff u).mpr ⟨inferInstance,inferInstance,inferInstance⟩
  have : IsAffine k.image := isAffine_of_isAffineHom k.imageι
  have : IsFinite u := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance,isAffineHom_of_isAffine _⟩
  have := IsLocallyArtinian.of_locallyQuasiFinite u
  let c := G.X.j.hom ≫ k.toImage
  have hc : c ≫ k.imageι = (G.v ≫ P.v).hom := by
    apply (cancel_mono i.hom).mp
    unfold c
    rw [Category.assoc G.X.j.hom k.toImage k.imageι,k.toImage_imageι,Category.assoc,hki]
    exact congrArg SFT.Hom.hom G.atlas
  have : IsOpenImmersion (c ≫ k.imageι) := by
    rw [hc]; change IsOpenImmersion (G.v.hom ≫ P.v.hom); infer_instance
  have := G.irr
  have := G.etale
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  have hd : 0 < topologicalKrullDim G.C.X := by rw [Resolved.etale_dim (G.v ≫ P.g)]; exact P.pos
  have : LocallyQuasiFinite (c ≫ k.imageι) :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified _
  have : LocallyQuasiFinite c := LocallyQuasiFinite.of_comp c k.imageι
  exact hd.not_ge (c.dim_le_of_locallyQuasiFinite.trans
    (topologicalKrullDim_zero_of_discreteTopology k.image))
/-- In dimension one, the map to the closure is finite even if the
closure is singular or has other components. -/
theorem finite_of_curve [IsOpenImmersion i.hom] (hd : topologicalKrullDim P.O.X = 1) :
    IsFinite G.a.hom ∧ (range G.X.j.hom)ᶜ.Finite :=
  WindowCompletion.finite_of_open_curve G.a G.open_on_window (G.dim_eq.trans hd)
end Graph

/-- A finite family covers the closure of the entire atlas image. This also
applies to a part of a reducible compactification. Properness, not a lift
assumption at the missing points, supplies the centres. -/
theorem graphs_cover (Y : WindowCompletion P.O) {T : SchFT ℂ} [IsProjective T.π]
    (i : J.obj ⟶ T) : ∃ s : Finset (P.Graph Y i),
      ∀ y ∈ closure (range i.hom), ∃ B ∈ s, y ∈ range B.a.hom := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace P.T.π
  let U (B : P.Graph Y i) := range B.v.hom
  have op (B : P.Graph Y i) : IsOpen (U B) := by
    have := B.op
    exact B.v.hom.isOpenEmbedding.isOpen_range
  have cover : univ ⊆ ⋃ B, U B := fun x _ ↦ mem_iUnion.mpr (P.graph_through Y i x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  let Z := ⋃ B ∈ s, range B.a.hom
  have hc : IsClosed Z := by
    refine s.finite_toSet.isClosed_biUnion fun B _ ↦ ?_
    have : IsProper (B.a.hom ≫ T.π) := by rw [B.a.over]; exact IsProjective.isProper _
    have : IsProper B.a.hom := .of_comp _ T.π
    exact B.a.hom.isClosedMap.isClosed_range
  have sub : range (i.hom ∘ P.v.hom) ⊆ Z := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨B,hB⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hb,c,rfl⟩ := mem_iUnion.mp hB
    refine mem_biUnion hb ⟨B.X.j.hom c,?_⟩
    rw [← Scheme.Hom.comp_apply,show B.X.j.hom ≫ B.a.hom = ((B.v ≫ P.v) ≫ i).hom from
      congrArg SFT.Hom.hom B.atlas]
    rfl
  have sub' : range i.hom ⊆ Z := by
    rintro _ ⟨x,rfl⟩
    exact P.dense.induction_on x (hc.preimage i.hom.continuous) (fun z ↦ sub (mem_range_self z))
  refine ⟨s,fun y hy ↦ ?_⟩
  obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp (closure_minimal sub' hc hy)
  exact ⟨B,hB,h⟩
end Positive.Active.FinitePatch

namespace Positive.Active.SelectedFrame
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  (F : SelectedFrame G H L f P) {X Y : WindowCompletion P.O}

/-- Preserve the precise fixed loop, including its frame, when testing the
pullback of an old prime. This proves retention also on exceptional divisors. -/
theorem inverse_maxBoundary (q : X.T ⟶ Y.T) (sq : X.j ≫ q = Y.j) :
    q.hom ⁻¹' F.maxBoundary Y.tori ⊆ F.maxBoundary X.tori := by
  have off := F.maxBoundary_off Y.tori
  have hc := (WindowCompletion.inverse_snc q sq (F.maxBoundary_snc Y.tori).nc off).nc
  refine (F.discTest_iff_subset_maxBoundary X.tori hc.isClosed hc.isCartier ?_).mp ?_
  · rw [← WindowCompletion.over_open q sq]
    exact preimage_mono off
  intro r l s hl hs hsr fix d hd h
  have avoid := F.maxBoundary_discTest Y.tori r l s hl hs hsr fix (q.pt ∘ d)
    ((q.regAt_pt _).comp hd) (by
      filter_upwards [h] with z hz
      change Y.j.pt (l z) = q.pt (d z)
      rw [← sq,SFT.pt_comp]
      exact congrArg q.pt hz)
  change (q.hom.pt (d 0).val).support ∉ _ at avoid
  rw [Scheme.pt.support_pt] at avoid
  exact avoid

/-- The logarithmic discrepancy of the two *maximal tested* pairs is
effective; there is no input about the exceptional orders. -/
theorem maxBoundary_discrepancy (q : X.T ⟶ Y.T) (sq : X.j ≫ q = Y.j) :
    Eff (logCanonical X.T.π (F.maxBoundary X.tori) /
      q.hom.lineMap (logCanonical Y.T.π (F.maxBoundary Y.tori))) := by
  apply eff_of_support q.hom q.over (F.maxBoundary_snc Y.tori).nc
    (F.maxBoundary_snc X.tori).nc (F.inverse_maxBoundary q sq)
  let x := Classical.arbitrary P.O.X
  have eq : X.j.hom ≫ q.hom = Y.j.hom := congrArg SFT.Hom.hom sq
  have : Etale (X.j.hom ≫ q.hom) := by rw [eq]; infer_instance
  exact ⟨X.j.hom x,((X.j.hom ≫ q.hom).etaleAt x).of_open,
    fun hx ↦ F.maxBoundary_off X.tori hx (mem_range_self x)⟩

/-- Transfer positivity from the old completion, not from an assumed
positive model for the new frame. -/
theorem big_on_refinement (q : X.T ⟶ Y.T) (sq : X.j ≫ q = Y.j)
    (hb : Big (logCanonical Y.T.π (F.maxBoundary Y.tori))) :
    Big (logCanonical X.T.π (F.maxBoundary X.tori)) := by
  have : IsDominant X.j.hom := ⟨X.dense⟩
  have : IsDominant Y.j.hom := ⟨Y.dense⟩
  have : IsProper (q.hom ≫ Y.T.π) := by rw [q.over]; exact IsProjective.isProper _
  have : IsProper q.hom := .of_comp _ Y.T.π
  have bq : Birat q.hom := Birat.of_dominant_section
    (show X.j.hom ≫ q.hom = Y.j.hom from congrArg SFT.Hom.hom sq)
  have := QuasiCompact.compactSpace_of_compactSpace Y.T.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.T.π
  simpa only [mul_div_cancel] using (hb.pull_birat bq).mul_eff (F.maxBoundary_discrepancy q sq)

/-- On the very RET sheet over the chosen refinement, the twist by one
copy of the active divisor cancels the logarithmic pole. -/
theorem canonical_on_twist (ρ : F.Restriction) {l : ℕ}
    (T : ρ.Twisted X (logCanonical X.T.π (F.maxBoundary X.tori)) l) :
    Big (canonical T.B.Z.π) := by
  have := T.B.integral
  have eff := T.B.log_eff_of_discTest (F.maxBoundary_discTest X.tori)
    (F.maxBoundary_snc X.tori).nc (F.maxBoundary_off X.tori)
  have hb := (T.big 1 (Nat.succ_pos l)).mul_eff eff
  rw [SheetModel.twist,pow_one,mul_comm (_ / _) (_ / _),div_mul_div_cancel] at hb
  rw [← T.B.μ.over]
  exact (mul_div_cancel_right (canonical (T.B.μ.hom ≫ X.T.π))
    (boundaryLine T.B.boundary.divisor)) ▸
    (show Big (canonical (T.B.μ.hom ≫ X.T.π) * boundaryLine T.B.boundary.divisor /
      boundaryLine T.B.boundary.divisor) from hb)

/-- Resolve a prescribed projective map and realize a general-type sheet
*over this graph*, with an arbitrary prescribed lower depth. -/
theorem sheet_over_graph (ρ : F.Restriction) (Y : WindowCompletion P.O)
    (hb : Big (logCanonical Y.T.π (F.maxBoundary Y.tori)))
    {U : SchFT ℂ} [IsProjective U.π] (g : P.O ⟶ U) (l : ℕ) :
    ∃ (X : WindowCompletion P.O) (q : X.T ⟶ Y.T) (a : X.T ⟶ U)
      (T : ρ.Twisted X (logCanonical X.T.π (F.maxBoundary X.tori)) l),
      X.j ≫ q = Y.j ∧ X.j ≫ a = g ∧ q.hom ⁻¹' range Y.j.hom = range X.j.hom ∧
      Big (logCanonical X.T.π (F.maxBoundary X.tori)) ∧ Big (canonical T.B.Z.π) := by
  obtain ⟨X,q,a,sq,sa,ho⟩ := Y.extend_over g
  have hx := F.big_on_refinement q sq hb
  obtain ⟨T⟩ := ρ.exists_twisted X hx l
  exact ⟨X,q,a,T,sq,sa,ho,hx,F.canonical_on_twist ρ T⟩

section AtlasExtension
open CurvePeriod
variable {T : SchFT ℂ} {i : J.obj ⟶ T} [IsOpenImmersion i.hom] (B : P.Graph Y i)

/-- At every point over the atlas (not just over the finite patch), use
one chart of the original frame. Its orbit is specified on the whole
neighbourhood, even when the graph contracts a positive-dimensional fibre. -/
theorem represents_over_atlas (y : B.X.T.ratPt) (hy : B.a.pt y ∈ range i.pt) :
    ∃ U q, y ∈ U ∧ Represents B.X.j (F.period ∘ (B.v ≫ P.g).pt) U q ∧
      ∃ z, ∀ w ∈ U, ∃ x : J.obj.ratPt, i.pt x = B.a.pt w ∧ x ∈ F.A z ∧ q w = F.q z x := by
  obtain ⟨z,hz⟩ := hy
  let : Nonempty J.obj.ratPt := ⟨z⟩
  let u : T.ratPt → J.obj.ratPt := Function.invFun i.pt
  have hi := i.isOpenEmbedding_pt (Sp.pt (.id ℂ))
  have hu : Function.LeftInverse u i.pt := Function.leftInverse_invFun hi.injective
  let t : B.X.T.ratPt → J.obj.ratPt := u ∘ B.a.pt
  let U := B.a.pt ⁻¹' (i.pt '' F.A z)
  have op : IsOpen U := (hi.isOpenMap _ (F.opened z)).preimage (B.a.continuous_pt _)
  have mt : MapsTo t U (F.A z) := by
    rintro w ⟨x,hx,he⟩
    change u (B.a.pt w) ∈ _
    rwa [← he,hu x]
  have ht : HolOn t U := by
    rintro w ⟨x,_,he⟩
    have hh : HolAt u (B.a.pt w) := by
      rw [← he]; exact ((i.holIsoAt_pt x).symm (r := u) (Eventually.of_forall hu)).holAt
    exact hh.comp (B.a.regAt_pt w)
  have hol : HolOn (F.q z) (F.A z) := by
    rw [F.eq]
    exact fun x hx ↦ ((L _).hol_extend (F.sub z hx)).comp (f.regAt_pt x)
  refine ⟨U,F.q z ∘ t,⟨z,F.mem z,hz⟩,⟨op,fun _ hw ↦ (hol (mt hw)).comp (ht hw),
    ChartHorizontal.comp (F.horizontal z) (F.opened z) hol ht mt,?_⟩,?_⟩
  · intro c hc
    have et : t (B.X.j.pt c) = P.v.pt (B.v.pt c) := by
      change u (B.a.pt (B.X.j.pt c)) = _
      rw [← SFT.pt_comp,B.atlas,SFT.pt_comp,SFT.pt_comp,hu _]
    have h := mt hc
    rw [et,← F.obj] at h
    change Quotient.mk _ (F.q z (t (B.X.j.pt c))) = F.period ((B.v ≫ P.g).pt c)
    rw [et,SFT.pt_comp,← F.obj,← F.base]
    exact F.lift z _ h
  · refine ⟨z,?_⟩
    rintro w ⟨x,hx,he⟩
    refine ⟨x,he,hx,?_⟩
    change F.q z (u (B.a.pt w)) = F.q z x
    rw [← he,hu x]

/-- Exceptional divisors with centre in the atlas contribute no obstructions
for the pulled-back period on this chart, in any dimension. -/
theorem badSupport_off_atlas :
    badSupport B.X.j (F.period ∘ (B.v ≫ P.g).pt) ⊆ (B.a.hom ⁻¹' range i.hom)ᶜ := by
  rintro _ ⟨y,hy,rfl⟩ h
  have hm : B.a.pt y ∈ range i.pt := by
    rw [i.ratPt_mem_range]
    change (B.a.hom.pt y.val).support ∈ _
    rw [Scheme.pt.support_pt]; exact h
  obtain ⟨U,q,hu,hq,-⟩ := F.represents_over_atlas B y hm
  exact hy.2 ⟨U,q,hu,hq⟩

/-- A loop in the patch whose object path stays in one frame chart fixes
*every* frame in the descended system. No faithfulness assumption on the
period or on the finite RET quotient is used. -/
theorem fixed_in_chart {x : P.T.ratPt} (p : Path x x) (z : J.obj.ratPt)
    (hp : ∀ t, P.v.pt (p t) ∈ F.A z) :
    F.B.FixedLoop F.C.covering F.C.laws (.mk (p.map F.B.etale.continuous)) := by
  obtain ⟨ρ⟩ := F.has_restriction
  let := ρ.top
  apply (F.B.fixedLoop_iff F.C.covering F.C.laws ρ.hv ρ.comparison _).mpr
  intro w
  let u : F.B.base ⁻¹' {F.B.base x} := ⟨x,rfl⟩
  apply (ρ.comparison.over u).injective
  rw [← (F.B.represents_map p).apply ρ.comparison F.C.covering F.C.laws ρ.hv w]
  let b := ρ.comparison.over u w
  let r := p.map F.B.cont
  let l := F.C.covering.liftPath r.toContinuousMap b.val (r.source.trans b.property.symm)
  have lift (t) : F.C.Z.proj (l t) = r t := congrFun
    (F.C.covering.liftPath_lifts r.toContinuousMap b.val (r.source.trans b.property.symm)) t
  let e := F.C.Z.localTriv z
  have hl (t) : l t ∈ e.source := by
    rw [Bundle.Trivialization.mem_source]
    change F.C.Z.proj (l t) ∈ F.C.Z.baseSet z
    rw [F.C.base,lift]
    change F.B.obj (p t) ∈ F.A z
    rw [F.obj]; exact hp t
  have hc : Continuous (fun t ↦ (e (l t)).2) :=
    (e.continuousOn.comp_continuous l.continuous hl).snd
  have he : e (l 1) = e (l 0) := by
    refine Prod.ext ?_ (((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace 1 0)
    rw [e.coe_fst (hl 1),e.coe_fst (hl 0),lift,lift,r.target,r.source]
  apply Subtype.ext
  change l 1 = b.val
  exact (e.toOpenPartialHomeomorph.injOn (hl 1) (hl 0) he).trans
    (F.C.covering.liftPath_zero _ _ _)

open TransverseOrders BoundaryDetection

/-- A small punctured circle at any point above the atlas, including an SNC
crossing, lifts to a *single* atlas chart. Test it on the original quotient
completion with the actual map of the graph. -/
theorem misses_maxBoundary (y : B.X.T.ratPt) (hy : B.a.pt y ∈ range i.pt) :
    B.d.hom y.val.support ∉ F.maxBoundary Y.tori := by
  classical
  obtain ⟨z,hz⟩ := hy
  let A := B.X.tori
  let e := (Fintype.equivFin (Scheme.Hom.active y.val.support A.I)).symm
  obtain ⟨τ,hτ,-⟩ := locally_normalTorus (y := y) (A.hs.sncAt _) A.support e
  obtain ⟨r,l,_,hl,hs,hsr,d,hd,hd0,hg,-⟩ := disc_of_orders (A.hs.sncAt _) A.support e hτ
    (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
  have op := (i.isOpenEmbedding_pt (Sp.pt (.id ℂ))).isOpenMap _ (F.opened z)
  have hy' : B.a.pt (d 0) ∈ i.pt '' F.A z := ⟨z,F.mem z,by rwa [hd0]⟩
  have near : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P.v.pt (B.v.pt (l w)) ∈ F.A z := by
    have ht := ((B.a.regAt_pt _).comp hd).continuousAt.eventually (op.eventually_mem hy')
    filter_upwards [hg,ht.filter_mono nhdsWithin_le_nhds] with w hw hm
    have eq : i.pt (P.v.pt (B.v.pt (l w))) = B.a.pt (d w) := by
      rw [← SFT.pt_comp,← SFT.pt_comp,← Category.assoc,← B.atlas,SFT.pt_comp,← hw]; rfl
    obtain ⟨u,hu,he⟩ := hm
    exact (i.isOpenEmbedding_pt (Sp.pt (.id ℂ))).injective (he.trans eq.symm) ▸ hu
  obtain ⟨s,hp,hpr,hh⟩ := small_circle near (hs.trans hsr)
  let m := B.v.pt ∘ l
  have hm : ContinuousOn m (punctured r) := (B.v.continuous_pt _).comp_continuousOn hl
  have fix := F.fixed_in_chart (transverseCircle hm hp hpr) z hh
  have hc := F.B.etale.continuous.comp_continuousOn hm
  have avoid := F.maxBoundary_discTest Y.tori r (F.B.base ∘ m) s hc hp hpr fix
    (B.d.pt ∘ d) ((B.d.regAt_pt _).comp hd) (by
      filter_upwards [hg] with w hw
      change Y.j.pt (F.B.base (B.v.pt (l w))) = B.d.pt (d w)
      rw [F.base,← SFT.pt_comp,← SFT.pt_comp,← Category.assoc,← B.quotient,SFT.pt_comp,← hw]; rfl)
  change (B.d.hom.pt (d 0).val).support ∉ _ at avoid
  rwa [Scheme.pt.support_pt,hd0] at avoid

/-- The *scheme-theoretic support*, not just the set of analytic obstructions,
is confined to infinity. Pass from complex points by local closedness. -/
theorem maxBoundary_off_atlas :
    B.d.hom ⁻¹' F.maxBoundary Y.tori ⊆ (B.a.hom ⁻¹' range i.hom)ᶜ := by
  intro x hx ha
  have ne : (B.d.hom ⁻¹' F.maxBoundary Y.tori ∩ B.a.hom ⁻¹' range i.hom).Nonempty := ⟨x,hx,ha⟩
  obtain ⟨y,hd,hi⟩ := SFT.exists_ratPt_mem (X := B.X.T) ne
    ((((F.maxBoundary_snc Y.tori).nc.isClosed.preimage B.d.hom.continuous).isLocallyClosed).inter
      (i.hom.isOpenEmbedding.isOpen_range.preimage B.a.hom.continuous).isLocallyClosed)
  apply F.misses_maxBoundary B y _ hd
  rw [i.ratPt_mem_range]
  change (B.a.hom.pt y.val).support ∈ _
  rw [Scheme.pt.support_pt]; exact hi

omit [IsOpenImmersion i.hom] in
/-- The reduced pullback of the tested divisor is SNC on the actual graph,
with no extra resolution or normal-crossing assumption. -/
theorem graph_snc : SNC B.X.T.π (B.d.hom ⁻¹' F.maxBoundary Y.tori) := by
  apply B.X.inverse_snc_of_off (Y := Y) B.d (F.maxBoundary_snc Y.tori).nc
  rw [range_fst_of_isPullback B.cartesian.flip]
  exact preimage_mono (F.maxBoundary_off Y.tori)

omit [IsOpenImmersion i.hom] in
/-- Generically finite logarithmic pullback to an SNC divisor on the graph.
The divisor is allowed to be the genuine infinity of the normalization. -/
theorem big_on_graph_of_subset (hb : Big (logCanonical Y.T.π (F.maxBoundary Y.tori)))
    {D : Set B.X.T.X} (hs : SNC B.X.T.π D) (sub : B.d.hom ⁻¹' F.maxBoundary Y.tori ⊆ D)
    (off : D ⊆ (range B.X.j.hom)ᶜ) : Big (logCanonical B.X.T.π D) := by
  have := B.etale
  have := B.irr
  let c := Classical.arbitrary B.C.X
  have eq : B.X.j.hom ≫ B.d.hom = (B.v ≫ P.g).hom ≫ Y.j.hom :=
    congrArg SFT.Hom.hom B.quotient
  have : Etale (B.X.j.hom ≫ B.d.hom) := by rw [eq]; infer_instance
  have he := ((B.X.j.hom ≫ B.d.hom).etaleAt c).of_open
  have eff := eff_of_support B.d.hom B.d.over (F.maxBoundary_snc Y.tori).nc hs.nc sub
    ⟨_,he,fun h ↦ off h (mem_range_self c)⟩
  have point : ∃ x, B.d.hom.EtaleAt x := ⟨_,he⟩
  have := dominant_of_etale_point point
  have := QuasiCompact.compactSpace_of_compactSpace Y.T.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.T.π
  have := QuasiCompact.compactSpace_of_compactSpace B.X.T.π
  have := quasiSeparatedSpace_of_quasiSeparated B.X.T.π
  have hb' : Big (B.d.hom.lineMap (logCanonical Y.T.π (F.maxBoundary Y.tori))) := by
    apply hb.pull_algebraic B.d.hom
    let := B.d.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point point
    exact Algebra.IsAlgebraic.of_finite _ _
  simpa only [mul_div_cancel] using hb'.mul_eff eff

omit [IsOpenImmersion i.hom] in
/-- The minimal support used for the pullback needs no prescribed SNC divisor. -/
theorem big_on_atlas_graph (hb : Big (logCanonical Y.T.π (F.maxBoundary Y.tori))) :
    Big (logCanonical B.X.T.π (B.d.hom ⁻¹' F.maxBoundary Y.tori)) := by
  apply F.big_on_graph_of_subset B hb (F.graph_snc B) Subset.rfl
  rw [range_fst_of_isPullback B.cartesian.flip]
  exact preimage_mono (F.maxBoundary_off Y.tori)

end AtlasExtension

/-- An independent geometric source of positivity. The forms are needed on
one chosen completion only, at full rank at just one stalk. -/
theorem big_of_ample_forms (Y : WindowCompletion P.O)
    {A : Fin (dim Y.T.X) → Y.T.X.Line}
    (ω : ∀ j, (A j).toMod.Hom (logCotangent Y.T.π (F.maxBoundary Y.tori)))
    {x : Y.T.X} (hi : LinearIndependent (Y.T.X.Os x) (fun j ↦ ModSh.lineCoeff (ω j) x))
    (ha : LineBundle.IsAmple (∏ j, A j)) :
    Big (logCanonical Y.T.π (F.maxBoundary Y.tori)) :=
  LogDifferential.big_logCanonical_of_forms (Higgs.sncn_of_dim (F.maxBoundary_snc Y.tori))
    ω hi ha.big

end Positive.Active.SelectedFrame

/-! ## The entire normalized part, not merely its smooth comparison open -/
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Positive.TheoremSix Positive.TheoremSix.Isolated
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
namespace Positive.Whole.NormalModification
attribute [local instance] NormalModification.qc FinitePatch.inc SelectedFrame.Restriction.top
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  {A : AtlasAction D a π} (M : NormalModification A) [IsAffine Z] [GroupoidLaws D]
  (e : π ≫ b = a ≫ D.p) [LocallyOfFiniteType π]
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} (P : RelativeScalarAtlas D b J)
local notation "p" => M.O.ι.fromNormalization

/-- Compactify the actual finite normalization over a *specified* projective
compactification of the node. Take the closed image of the joint graph with
an auxiliary affine-chart closure. The two proper squares ensure that its
hyperplane at infinity cuts out exactly the inverse image of node infinity.
No equation or normality of the given compactification is required. -/
theorem compactify_over {T : SchFT ℂ} [IsProjective T.π] (k : Z ⟶ T.X)
    [IsOpenImmersion k] (ek : k ≫ T.π = π) :
    ∃ (U : SchFT ℂ) (j : (M.complex e).obj ⟶ U) (d : U ⟶ T),
      IsProjective U.π ∧ IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
      IsProjective d.hom ∧ IsPullback p j.hom k d.hom ∧ d.hom ⁻¹' range k = range j.hom ∧
      ∃ (L : U.X.Line) (t : U.X.Raw), L.Reg t ∧ ∀ x, IsUnit (t x) ↔ x ∈ range j.hom := by
  have : IsAffine (M.complexGroupoid e).U := M.affine
  obtain ⟨V,i,hV,hi,_,L,t,ht,unit⟩ := FinitePatch.atlas_closure (M.complex e)
  let l := pullback.fst V.π T.π
  let r := pullback.snd V.π T.π
  have lr : l ≫ V.π = r ≫ T.π := pullback.condition
  let g := pullback.lift i.hom (p ≫ k) (by rw [Category.assoc,ek,i.over]; rfl)
  have gl : g ≫ l = i.hom := pullback.lift_fst ..
  have gr : g ≫ r = p ≫ k := pullback.lift_snd ..
  have : IsImmersion (g ≫ l) := by rw [gl]; infer_instance
  have := IsImmersion.of_comp g l
  have hv := IsProjective.comp l V.π
  have := IsProjective.isProper (l ≫ V.π)
  have := LocallyOfFiniteType.isLocallyNoetherian (l ≫ V.π)
  have := QuasiCompact.compactSpace_of_compactSpace (l ≫ V.π)
  have : AlgebraicGeometry.IsNoetherian (pullback V.π T.π) := {}
  have := g.isEmbedding.isInducing.noetherianSpace
  have := IsProjective.of_isClosedImmersion g.imageι
  have hu := IsProjective.comp g.imageι (l ≫ V.π)
  have : IsSFT (g.imageι ≫ l ≫ V.π) := by constructor
  let U : SchFT ℂ := ⟨_,g.imageι ≫ l ≫ V.π⟩
  let j : (M.complex e).obj ⟶ U := ⟨g.toImage,by
    change g.toImage ≫ g.imageι ≫ l ≫ V.π = _
    rw [← Category.assoc,g.toImage_imageι,← Category.assoc,gl,i.over]⟩
  let u := g.imageι ≫ l
  let d : U ⟶ T := ⟨g.imageι ≫ r,by rw [Category.assoc,← lr]⟩
  have jd : j.hom ≫ d.hom = p ≫ k := by
    change g.toImage ≫ g.imageι ≫ r = _
    rw [← Category.assoc,g.toImage_imageι,gr]
  have ju : j.hom ≫ u = i.hom := by
    change g.toImage ≫ g.imageι ≫ l = _
    rw [← Category.assoc,g.toImage_imageι,gl]
  have hj : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion g.toImage)
  have hd : DenseRange j.hom := g.toImage.denseRange
  have pd : IsProjective d.hom := IsProjective.comp g.imageι r
  have pu : IsProjective u := IsProjective.comp g.imageι l
  have := IsProjective.isProper d.hom
  have := IsProjective.isProper u
  have := M.finite
  have eq := proper_range j.hom (𝟙 (M.complex e).obj.X) i.hom u hd
    (ju.trans (Category.id_comp _).symm)
  refine ⟨U,j,d,hu,hj,hd,pd,proper_square _ _ _ _ hd jd,proper_range _ _ _ _ hd jd,
    _,_,ht.pull u,?_⟩
  intro x
  rw [Scheme.Hom.rawMap_apply,isUnit_map_iff,unit,← eq]
  rfl

/-- Only algebraic data from `immersed_part_data`. In particular there is
no lift, compactification, representation or positivity field here. -/
structure IsolatedChart where
  C : Positive.Active.Part (M.complex e)
  Q : FinitePatch C.complex
  f : C.complex.obj ⟶ J.obj
  k : C.atlas.R ⟶ R.R
  inside : range Q.v.hom ⊆ C.e.hom ⁻¹' (p ⁻¹' (M.O : Set Z))
  objects : f.hom ≫ P.u = C.e.hom ≫ p ≫ a
  arrows : k ≫ P.r = C.map ≫ pullback.fst D.t (p ≫ a)
  [finite : IsFinite f.hom]
  [arr : IsFinite k]
  source : k ≫ R.s = C.atlas.s ≫ f.hom
  target : IsPullback k C.atlas.t R.t f.hom
  [imm : IsImmersion (Q.v ≫ f).hom]

/-- The part and finite quotient are chosen inside the designated open of
this normalization, for every positive-dimensional closed node. -/
theorem exists_isolatedChart [IsClosedImmersion (pullback.lift π a e)]
    (hd : 0 < topologicalKrullDim Z) : Nonempty (M.IsolatedChart e P) := by
  obtain ⟨C⟩ := M.exists_part e hd
  obtain ⟨Q,f,k,hQ,hu,hr,hf,hk,ks,kt,imm⟩ := M.immersed_part_data e C P
  exact ⟨⟨C,Q,f,k,hQ,hu,hr,ks,kt⟩⟩

namespace IsolatedChart
attribute [local instance] finite arr imm
variable {M e P} (B : M.IsolatedChart e P)

def immersed : ImmersedPatch J := by
  have := (M.part_geometry e B.C).1
  have := (M.part_geometry e B.C).2.1
  exact ⟨B.C.atlas,B.C.complex,M.part_base e B.C,(M.part_geometry e B.C).2.2.1,
    B.C.saturatedConnected,(M.part_geometry e B.C).2.2.2.1,B.f,B.k,B.source,B.target,B.Q⟩

variable {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
  {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
  {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries H.Q}
  {period : J.obj.ratPt → Set (H.Domain β)} {hr : L.Resolves i J.reduced.obj.π r}
  [Countable Γ] [IsAffine R.U] (h : ContinuationData J hr hΓ period)

/-- The identity comparison is on the entire normalized part. Only the
finite quotient `Q` has been chosen over the isomorphism open. -/
def frame :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    SelectedFrame Γ W (h.normalizedGerms B.immersed).choose (𝟙 B.C.complex.obj) B.Q :=
  h.normalizedFrame B.immersed

theorem frame_orbits :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let F := B.frame h
    ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (B.f.pt y) :=
  h.normalizedFrame_period B.immersed

/-- The period relation on the finite quotient is exactly the original
one, even for points lying in different sheets of the atlas. -/
theorem period_iff (u v : B.Q.T.ratPt) :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    (B.frame h).period (B.Q.g.pt u) = (B.frame h).period (B.Q.g.pt v) ↔
      period (B.f.pt (B.Q.v.pt u)) = period (B.f.pt (B.Q.v.pt v)) := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let F := B.frame h
  have he (x : B.Q.T.ratPt) :
      Quotient.mk (MulAction.orbitRel Γ (Flag (H.model β))) (F.q (B.Q.v.pt x) (B.Q.v.pt x)) =
        F.period (B.Q.g.pt x) := by
    rw [← F.obj,← F.base]
    exact F.lift _ x (F.mem _)
  rw [← he u,← he v,Quotient.eq,MulAction.orbitRel_apply,← MulAction.orbit_eq_iff,
    B.frame_orbits h _ _ (F.mem _),B.frame_orbits h _ _ (F.mem _)]
  exact (Set.image_injective.mpr Subtype.val_injective).eq_iff

omit [IsAffine R.U] in
/-- Use a projective closure of the *whole* normalization. The graphs cover
precisely the required centres on its chosen part, including points outside
`p ⁻¹ᵁ M.O`. No set of exceptional centres has to be supplied. -/
theorem graph_models (Y : WindowCompletion B.Q.O) :
    ∃ (T : SchFT ℂ) (j : (M.complex e).obj ⟶ T) (s : Finset (B.Q.Graph Y (B.C.inc ≫ j))),
      IsProjective T.π ∧ IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
      (∀ y ∈ closure (range (B.C.inc ≫ j).hom), ∃ G ∈ s, y ∈ range G.a.hom) ∧
      (∀ x : B.C.complex.obj.ratPt, ∃ G ∈ s, ∃ y, G.a.pt y = (B.C.inc ≫ j).pt x) ∧
      ∀ G : B.Q.Graph Y (B.C.inc ≫ j), SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ := by
  have : IsAffine (M.complexGroupoid e).U := M.affine
  obtain ⟨T,j,hp,ho,hd,_,t,ht,hunit⟩ := FinitePatch.atlas_closure (M.complex e)
  obtain ⟨s,hs⟩ := B.Q.graphs_cover Y (B.C.inc ≫ j)
  refine ⟨T,j,s,hp,ho,hd,hs,?_,?_⟩
  · intro x
    obtain ⟨G,hg,hm⟩ := hs _ (subset_closure
      (((B.C.inc ≫ j).ratPt_mem_range _).mp (mem_range_self x)))
    exact ⟨G,hg,(G.a.ratPt_mem_range _).mpr hm⟩
  · intro G
    exact G.X.snc_at_infinity G.a ht hunit (G.inside_part B.C.inc j)

section Node
variable {Y : WindowCompletion B.Q.O} {U T : SchFT ℂ} {j : (M.complex e).obj ⟶ U}
  (G : B.Q.Graph Y (B.C.inc ≫ j)) (k : Z ⟶ T.X) [IsOpenImmersion k] (d : U ⟶ T)

omit [IsAffine R.U] in
/-- The finite normalization need not be open at the centre. On the
original window it *is* an isomorphism; this suffices for birationality
of the composite over the underlying, possibly singular, node. -/
theorem open_over_node (sq : IsPullback p j.hom k d.hom) :
    IsOpenImmersion (G.X.j.hom ≫ (G.a ≫ d).hom) := by
  have := G.op
  have hw : IsOpenImmersion ((B.Q.v.hom ≫ B.C.e.hom) ≫ p) := by
    apply window_open_of_normalization
    rw [M.O.range_ι]
    rintro _ ⟨x,rfl⟩
    exact B.inside (mem_range_self x)
  have ha : G.X.j.hom ≫ G.a.hom = ((G.v ≫ B.Q.v) ≫ B.C.inc ≫ j).hom :=
    congrArg SFT.Hom.hom G.atlas
  change IsOpenImmersion (G.X.j.hom ≫ G.a.hom ≫ d.hom)
  rw [← Category.assoc,ha]
  change IsOpenImmersion (((G.v.hom ≫ B.Q.v.hom) ≫ B.C.e.hom ≫ j.hom) ≫ d.hom)
  rw [Category.assoc,Category.assoc,Category.assoc,sq.w.symm,← Category.assoc B.Q.v.hom,
    ← Category.assoc _ p]
  infer_instance

omit [IsAffine R.U] in
/-- The prescribed compactification can have an arbitrary singular or
non-Cartier boundary. On the graph the two inverse images coincide as sets,
and the two log-general-type tests use exactly the same smooth pair. -/
theorem node_image_iff [IsOpenImmersion j.hom] (sq : IsPullback p j.hom k d.hom)
    (hs : SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ) :
    let c := (G.a ≫ d).hom
    (c ⁻¹' range k)ᶜ = (G.a.hom ⁻¹' range j.hom)ᶜ ∧
      Resolves (c.imageι ≫ T.π) (c.imageι ⁻¹' (range k)ᶜ) c.toImage ∧
      (LogGeneral (c.imageι ≫ T.π) (c.imageι ⁻¹' (range k)ᶜ) ↔
        LogGeneral (G.a.hom.imageι ≫ U.π) (G.a.hom.imageι ⁻¹' (range j.hom)ᶜ)) := by
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  have ho := B.open_over_node G k d sq
  have eq : (G.a ≫ d).hom ⁻¹' (range k)ᶜ = (G.a.hom ⁻¹' range j.hom)ᶜ := by
    exact congrArg (fun s : Set U.X ↦ (G.a.hom ⁻¹' s)ᶜ) (range_fst_of_isPullback sq.flip).symm
  have ht : SNC G.X.T.π ((G.a ≫ d).hom ⁻¹' (range k)ᶜ) := eq.symm ▸ hs
  refine ⟨eq,WindowCompletion.resolves_to_image _ ho ht,?_⟩
  dsimp only
  rw [WindowCompletion.logGeneral_to_image_iff _ ho ht,
    G.logGeneral_image_iff (D := (range j.hom)ᶜ) hs,eq]
  rfl

omit [IsAffine R.U] in
/-- For an integral compactification the same assertion concerns the
*whole* original target with the actual boundary of `Z`, not its image. -/
theorem node_logGeneral_iff [IsIntegral T.X] (sq : IsPullback p j.hom k d.hom)
    (hs : SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ) :
    LogGeneral T.π (range k)ᶜ ↔ Big (logCanonical G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ) := by
  have eq : (G.a ≫ d).hom ⁻¹' (range k)ᶜ = (G.a.hom ⁻¹' range j.hom)ᶜ := by
    exact congrArg (fun s : Set U.X ↦ (G.a.hom ⁻¹' s)ᶜ) (range_fst_of_isPullback sq.flip).symm
  have ht : SNC G.X.T.π ((G.a ≫ d).hom ⁻¹' (range k)ᶜ) := eq.symm ▸ hs
  have hr := WindowCompletion.resolves_of_open _ (B.open_over_node G k d sq) ht
  rw [canonicalSpec.logGeneral_iff hr,(G.a ≫ d).over,eq]

end Node

omit [IsAffine R.U] in
/-- Simultaneous models above the given node compactification and quotient.
The finite list covers the closure of the chosen part on *both* sides.
Every graph over this closure resolves its own closed image downstairs. -/
theorem graphs_over_node (Y : WindowCompletion B.Q.O) {T : SchFT ℂ} [IsProjective T.π]
    (k : Z ⟶ T.X) [IsOpenImmersion k] (ek : k ≫ T.π = π) :
    ∃ (U : SchFT ℂ) (j : (M.complex e).obj ⟶ U) (d : U ⟶ T)
      (s : Finset (B.Q.Graph Y (B.C.inc ≫ j))),
      IsProjective U.π ∧ IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
      IsProjective d.hom ∧ IsPullback p j.hom k d.hom ∧
      (∀ y ∈ closure (range (B.C.inc ≫ j).hom), ∃ G ∈ s, y ∈ range G.a.hom) ∧
      (∀ y ∈ closure (range (B.C.e.hom ≫ p ≫ k)), ∃ G ∈ s, y ∈ range (G.a ≫ d).hom) ∧
      ∀ G : B.Q.Graph Y (B.C.inc ≫ j),
        SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ ∧
        ((G.a ≫ d).hom ⁻¹' range k)ᶜ = (G.a.hom ⁻¹' range j.hom)ᶜ ∧
        Resolves ((G.a ≫ d).hom.imageι ≫ T.π) ((G.a ≫ d).hom.imageι ⁻¹' (range k)ᶜ)
          (G.a ≫ d).hom.toImage := by
  obtain ⟨U,j,d,hU,hj,hd,hp,sq,_,L,t,ht,unit⟩ := M.compactify_over e k ek
  obtain ⟨s,cover⟩ := B.Q.graphs_cover Y (B.C.inc ≫ j)
  refine ⟨U,j,d,s,hU,hj,hd,hp,sq,cover,?_,?_⟩
  · have := IsProjective.isProper d.hom
    have eq : range (B.C.e.hom ≫ p ≫ k) = d.hom '' range (B.C.inc ≫ j).hom := by
      rw [sq.w,← Category.assoc,← Set.range_comp]; rfl
    rw [eq,d.hom.isClosedMap.closure_image_eq_of_continuous d.hom.continuous]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨G,hG,x,rfl⟩ := cover z hz
    exact ⟨G,hG,x,rfl⟩
  · intro G
    have hs := G.X.snc_at_infinity G.a ht unit (G.inside_part B.C.inc j)
    obtain ⟨eq,res,-⟩ := B.node_image_iff G k d sq hs
    exact ⟨hs,eq,res⟩

omit [IsAffine R.U] in
/-- The comparison on objects is forced on *all* branches: even away
from the smooth window it factors through the original map of the node. -/
theorem objects_on_node :
    B.f.hom = B.C.e.hom ≫ p ≫ pullback.lift π a e ≫ P.base.isoPullback.inv := by
  apply P.base.hom_ext
  · rw [Category.assoc,Category.assoc,Category.assoc,P.base.isoPullback_inv_fst,
      pullback.lift_fst]
    exact B.f.over.trans B.C.e.over.symm
  · rw [Category.assoc,Category.assoc,Category.assoc,P.base.isoPullback_inv_snd,
      pullback.lift_snd]
    exact B.objects

omit [IsAffine R.U] in
/-- Use any graph on a different closure of the normalization as a test
for the given integral node compactification. Resolve the joint map on its
*own* component and compare actual infinities, not the chart complements. -/
theorem compare_node {Y : WindowCompletion B.Q.O} {U : SchFT ℂ}
    {j : (M.complex e).obj ⟶ U} [IsOpenImmersion j.hom]
    (G : B.Q.Graph Y (B.C.inc ≫ j)) (hs : SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ)
    {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (k : Z ⟶ T.X) [IsOpenImmersion k] (ek : k ≫ T.π = π) :
    LogGeneral T.π (range k)ᶜ ↔ Big (logCanonical G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ) := by
  obtain ⟨U',j',d,_,hp,hj,_,_,sq,_,_,all⟩ := B.graphs_over_node Y k ek
  have := G.irr
  have := G.op
  have := G.cl
  have := G.etale
  have := G.finite
  have : Smooth G.C.π := by rw [← (G.v ≫ B.Q.g).over]; infer_instance
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple B.Q.O.π
  have : IsQuasiProjective G.C.π := (hL.pull_affine (G.v ≫ B.Q.g).hom).isQuasiProjective G.C.π
  let u := (G.v ≫ B.Q.v) ≫ B.C.inc
  obtain ⟨X,q,g,hq,hg,-⟩ := G.X.extend_over (u ≫ j')
  have hq' : X.j ≫ q ≫ G.d = (G.v ≫ B.Q.g) ≫ Y.j := by rw [← Category.assoc,hq,G.quotient]
  have hg' : X.j ≫ g = (G.v ≫ B.Q.v) ≫ B.C.inc ≫ j' := hg.trans (Category.assoc ..)
  let G' : B.Q.Graph Y (B.C.inc ≫ j') := ⟨G.C,G.v,X,q ≫ G.d,g,hq',hg'⟩
  have h' := (all G').1
  refine (B.node_logGeneral_iff G' k d sq h').trans ?_
  exact WindowCompletion.big_infinity_iff (X := X) (Y := G.X) u j' j g G.a hg
    (G.atlas.trans (Category.assoc ..).symm) h' hs

include B in
omit [IsAffine R.U] in
/-- No resolution, divisor test or analytic hypothesis is needed for
invariance of the actual log-general-type assertion of the node. -/
theorem node_invariant {T T' : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    [IsIntegral T'.X] [IsProjective T'.π] (k : Z ⟶ T.X) [IsOpenImmersion k]
    (ek : k ≫ T.π = π) (k' : Z ⟶ T'.X) [IsOpenImmersion k'] (ek' : k' ≫ T'.π = π) :
    LogGeneral T.π (range k)ᶜ ↔ LogGeneral T'.π (range k')ᶜ := by
  obtain ⟨Y⟩ := B.Q.exists_windowCompletion
  obtain ⟨U,j,_,hp,hj,_,_,_,hs⟩ := B.graph_models Y
  have := B.Q.ne
  obtain ⟨G,-⟩ := B.Q.graph_through Y (B.C.inc ≫ j) (Classical.arbitrary B.Q.T.X)
  exact (B.compare_node G (hs G) k ek).trans (B.compare_node G (hs G) k' ek').symm

section Models
open CurvePeriod
variable {Y : WindowCompletion B.Q.O} {T : SchFT ℂ} {j : (M.complex e).obj ⟶ T}
  [IsOpenImmersion j.hom] (G : B.Q.Graph Y (B.C.inc ≫ j))

/-- On any fibre over the normalization, including over the singular centres,
we recover the original period on a whole neighbourhood, not just a limit at
one point. The representative is holomorphic and horizontal. -/
theorem represents_on_normalization (y : G.X.T.ratPt) (hy : G.a.pt y ∈ range j.pt) :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let F := B.frame h
    ∃ U q, y ∈ U ∧ Represents G.X.j (F.period ∘ (G.v ≫ B.Q.g).pt) U q ∧
      ∀ w ∈ U, ∃ x : B.C.complex.obj.ratPt, (B.C.inc ≫ j).pt x = G.a.pt w ∧
        MulAction.orbit Γ (q w) = Subtype.val '' period (B.f.pt x) := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let F := B.frame h
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  have hm : G.a.pt y ∈ range (B.C.inc ≫ j).pt := by
    rw [SFT.Hom.ratPt_mem_range] at hy ⊢
    change (G.a.hom.pt y.val).support ∈ _ at hy ⊢
    rw [Scheme.pt.support_pt] at hy ⊢
    change y.val.support ∈ G.a.hom ⁻¹' range (B.C.inc ≫ j).hom
    rwa [← G.over_part B.C.inc j]
  obtain ⟨U,q,hu,hq,z,hz⟩ := F.represents_over_atlas G y hm
  refine ⟨U,q,hu,hq,?_⟩
  intro w hw
  obtain ⟨x,hx,hA,eq⟩ := hz w hw
  refine ⟨x,hx,?_⟩
  rw [eq]
  exact B.frame_orbits h z x hA

/-- At *every* point over `Z` the horizontal representative has the
orbit prescribed at the original node, not just at a chosen normalized
branch. The displayed point of `J` is determined by `z` alone. -/
theorem represents_on_node {V₀ : SchFT ℂ} (k : Z ⟶ V₀.X) [IsOpenImmersion k]
    (d : T ⟶ V₀) (sq : IsPullback p j.hom k d.hom) (y : G.X.T.ratPt)
    (hy : (G.a ≫ d).hom y.val.support ∈ range k) :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let F := B.frame h
    ∃ U q, y ∈ U ∧ Represents G.X.j (F.period ∘ (G.v ≫ B.Q.g).pt) U q ∧
      ∀ w ∈ U, ∃ (z : Z.pt ℂ) (x : J.obj.ratPt), k.pt z = (G.a ≫ d).hom.pt w.val ∧
        x.val = (pullback.lift π a e ≫ P.base.isoPullback.inv).pt z ∧
        MulAction.orbit Γ (q w) = Subtype.val '' period x := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  have hy' : G.a.pt y ∈ range j.pt := by
    rw [SFT.Hom.ratPt_mem_range]
    change (G.a.hom.pt y.val).support ∈ _
    rw [Scheme.pt.support_pt]
    have eq : range j.hom = d.hom ⁻¹' range k := range_fst_of_isPullback sq.flip
    rw [eq]; exact hy
  obtain ⟨U,q,hu,hq,hx⟩ := B.represents_on_normalization h G y hy'
  refine ⟨U,q,hu,hq,?_⟩
  intro w hw
  obtain ⟨x,he,ho⟩ := hx w hw
  refine ⟨(B.C.e.hom ≫ p).pt x.val,B.f.pt x,?_,?_,ho⟩
  · have hem : x.val.hom ≫ B.C.e.hom ≫ j.hom = w.val.hom ≫ G.a.hom :=
      congrArg (fun t ↦ t.val.hom) he
    apply Scheme.pt.ext
    change ((x.val.hom ≫ B.C.e.hom ≫ p) ≫ k) = w.val.hom ≫ G.a.hom ≫ d.hom
    rw [Category.assoc,Category.assoc,sq.w,← Category.assoc B.C.e.hom,
      ← Category.assoc,hem,Category.assoc]
  · apply Scheme.pt.ext
    change x.val.hom ≫ B.f.hom = (x.val.hom ≫ B.C.e.hom ≫ p) ≫ _
    rw [B.objects_on_node,Category.assoc,Category.assoc]

/-- Neither the nonextension locus nor the reduced inverse image of the
quotient's tested boundary meets the inverse image of the normalization.
The latter is SNC, even at infinity. -/
theorem boundary_on_normalization :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let F := B.frame h
    badSupport G.X.j (F.period ∘ (G.v ≫ B.Q.g).pt) ⊆ (G.a.hom ⁻¹' range j.hom)ᶜ ∧
      G.d.hom ⁻¹' F.maxBoundary Y.tori ⊆ (G.a.hom ⁻¹' range j.hom)ᶜ ∧
      SNC G.X.T.π (G.d.hom ⁻¹' F.maxBoundary Y.tori) := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let F := B.frame h
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  rw [G.over_part B.C.inc j]
  exact ⟨F.badSupport_off_atlas G,F.maxBoundary_off_atlas G,F.graph_snc G⟩
open OAI.NumberTheory.Vojta.Geometry.Numerical

omit [IsAffine R.U] in
/-- The infinity used here is that of the whole normalization, *not* the
complement of the étale window. In particular the true boundary is nonempty. -/
theorem infinity_nonempty : (G.a.hom ⁻¹' range j.hom)ᶜ.Nonempty := by
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  have : IsAffine B.C.complex.obj.X := (M.part_geometry e B.C).2.1
  rw [G.over_part B.C.inc j]
  exact G.infinity_nonempty

include h in
/-- Count punctures only after filling *all* centres over the affine
normalization. For a rational graph, three distinct points must remain.
There is no hypothesis of positivity or on which punctures are retained. -/
theorem rational_infinity (hd : topologicalKrullDim Z = 1) (iso : G.X.T ≅ projectiveLine) :
    2 < (G.a.hom ⁻¹' range j.hom)ᶜ.ncard := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let F := B.frame h
  have := G.etale
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  have hf := (G.finite_of_curve (M.curve_patch e B.C B.Q B.inside hd)).2
  have hm : Prescribed.Translates Γ (H.model β) :=
    Prescribed.translates_action (complexRep β Γ) (iso_of_polarization β H.Q
      (Complex.I ^ H.weight) (H.form β) (subgroup_preserves H.Q Γ hΓ))
  have ht := rational_three G.X.j (F.period ∘ (G.v ≫ B.Q.g).pt) hm hf
    (F.curve_interior (G.v ≫ B.Q.g) G.X.j) iso
  exact ht.trans_le (ncard_le_ncard (B.boundary_on_normalization h G).1
    (hf.subset (compl_subset_compl.mpr (G.inside_part B.C.inc j))))

include h in
/-- A sharp residual case on a curve. Lack of bigness on the genuine
boundary forces negative canonical degree and a non-rational model. -/
theorem curve_infinity_of_not_big (hd : topologicalKrullDim Z = 1)
    (hs : SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ)
    (bad : ¬ Big (logCanonical G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ)) :
    degree (canonical G.X.T.π) < 0 ∧ ¬ Nonempty (G.X.T ≅ projectiveLine) := by
  have : IsOpenImmersion (B.C.inc ≫ j).hom := by
    change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
  have d := M.curve_patch e B.C B.Q B.inside hd
  have dg := G.dim_eq.trans d
  have hf := (G.finite_of_curve d).2.subset (compl_subset_compl.mpr (G.inside_part B.C.inc j))
  constructor
  · by_contra! hk
    apply bad
    apply big_of_degree G.X.T.π dg
    rw [logCanonical,degree_mul G.X.T.π dg,boundary_degree G.X.T.π dg hs hf]
    exact add_pos_of_nonneg_of_pos hk (Int.natCast_pos.mpr ((ncard_pos hf).mpr
      (B.infinity_nonempty G)))
  · rintro ⟨iso⟩
    exact bad (RationalLine.log_big iso dg hs hf (B.rational_infinity h G hd iso))
end Models

section Curves
open CurvePeriod OAI.NumberTheory.Vojta.Geometry.Numerical
variable (A e P)

/-- Starting at the original closed node and the given resolution, choose
its smooth-locus normalization and the graphs over the actual closure. The
ambient dimension bound implies the node bound; neither a continuation test
nor any boundary, positivity, or curve classification is an input. -/
theorem models_of_curve [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z)
    (hr : L.Resolves i J.reduced.obj.π r) (hd : topologicalKrullDim R.U ≤ 1)
    (hi : DenseRange i) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let h := continuation_of_curve hr hd hi hf ha hl
    ∃ (N : NormalModification A) (C : N.IsolatedChart e P) (Y : WindowCompletion C.Q.O)
      (T : SchFT ℂ) (j : (N.complex e).obj ⟶ T) (s : Finset (C.Q.Graph Y (C.C.inc ≫ j))),
      N.O = π.smoothLocus ∧ IsProjective T.π ∧ IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
      (∀ y ∈ closure (range (C.C.inc ≫ j).hom), ∃ G ∈ s, y ∈ range G.a.hom) ∧
      (∀ x : C.C.complex.obj.ratPt, ∃ G ∈ s, ∃ y, G.a.pt y = (C.C.inc ≫ j).pt x) ∧
      ∀ G ∈ s, let F := C.frame h
               let infD := (G.a.hom ⁻¹' range j.hom)ᶜ
               IsFinite G.a.hom ∧ topologicalKrullDim G.X.T.X = 1 ∧
               (∀ y, G.a.pt y ∈ range j.pt → ∃ U q, y ∈ U ∧
                 Represents G.X.j (F.period ∘ (G.v ≫ C.Q.g).pt) U q ∧
                 ∀ w ∈ U, ∃ x, (C.C.inc ≫ j).pt x = G.a.pt w ∧
                   MulAction.orbit Γ (q w) = Subtype.val '' period (C.f.pt x)) ∧
               G.d.hom ⁻¹' F.maxBoundary Y.tori ⊆ infD ∧ SNC G.X.T.π infD ∧
               infD.Finite ∧ infD.Nonempty ∧ (∀ _ : G.X.T ≅ projectiveLine, 2 < infD.ncard) ∧
               ((Big (logCanonical G.X.T.π infD) ∧
                 LogGeneral (G.a.hom.imageι ≫ T.π) (G.a.hom.imageι ⁻¹' (range j.hom)ᶜ)) ∨
                 (degree (canonical G.X.T.π) < 0 ∧ ¬ Nonempty (G.X.T ≅ projectiveLine))) := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let h := continuation_of_curve hr hd hi hf ha hl
  let k := pullback.lift π a e ≫ P.base.isoPullback.inv
  have dz : topologicalKrullDim Z = 1 := le_antisymm
    (k.dim_le_of_locallyQuasiFinite.trans hd) ((WithBot.one_le_iff_pos _).mpr pos)
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,hN⟩ := A.normal_modification
  obtain ⟨C⟩ := N.exists_isolatedChart e P pos
  obtain ⟨Y⟩ := C.Q.exists_windowCompletion
  obtain ⟨T,j,s,hp,ho,hj,hc,hx,hs⟩ := C.graph_models Y
  have : IsOpenImmersion (C.C.inc ≫ j).hom := by
    change IsOpenImmersion (C.C.e.hom ≫ j.hom); infer_instance
  refine ⟨N,C,Y,T,j,s,hN,hp,ho,hj,hc,hx,?_⟩
  intro G _
  have d := N.curve_patch e C.C C.Q C.inside dz
  obtain ⟨fin,bd⟩ := G.finite_of_curve d
  refine ⟨fin,G.dim_eq.trans d,C.represents_on_normalization h G,
    (C.boundary_on_normalization h G).2.1,hs G,
    bd.subset (compl_subset_compl.mpr (G.inside_part C.C.inc j)),C.infinity_nonempty G,
    C.rational_infinity h G dz,?_⟩
  by_cases big : Big (logCanonical G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ)
  · exact Or.inl ⟨big,(G.logGeneral_image_iff (D := (range j.hom)ᶜ) (hs G)).mpr big⟩
  · exact Or.inr (C.curve_infinity_of_not_big h G dz (hs G) big)

include A in
/-- No choice of a normalized part or completion occurs in this interface.
For the prescribed (possibly singular) integral compactification we construct
one finite smooth birational model. Its interior supports the original
period, and exactly the points over node infinity are counted in its degree. -/
theorem curve_over_node [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z)
    (hr : L.Resolves i J.reduced.obj.π r) (hd : topologicalKrullDim R.U ≤ 1)
    (hi : DenseRange i) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (k : Z ⟶ T.X) [IsOpenImmersion k] (ek : k ≫ T.π = π) :
    letI := H.flagAction β Γ hΓ
    ∃ (X : SchFT ℂ) (g : X ⟶ T), let Δ := (g.hom ⁻¹' range k)ᶜ
      IsIntegral X.X ∧ Smooth X.π ∧ IsProjective X.π ∧ topologicalKrullDim X.X = 1 ∧
      IsFinite g.hom ∧ Resolves T.π (range k)ᶜ g.hom ∧ SNC X.π Δ ∧ Δ.Finite ∧ Δ.Nonempty ∧
      (∀ y : X.ratPt, g.hom y.val.support ∈ range k →
        ∃ (U : Set X.ratPt) (q : X.ratPt → Flag (H.model β)), y ∈ U ∧ IsOpen U ∧
          HolOn q U ∧ ChartHorizontal U q ∧
          ∀ w ∈ U, ∃ (z : Z.pt ℂ) (x : J.obj.ratPt), k.pt z = g.hom.pt w.val ∧
            x.val = (pullback.lift π a e ≫ P.base.isoPullback.inv).pt z ∧
            MulAction.orbit Γ (q w) = Subtype.val '' period x) ∧
      (LogGeneral T.π (range k)ᶜ ↔ 0 < degree (canonical X.π) + (Δ.ncard : ℤ)) ∧
      (∀ _ : X ≅ projectiveLine, 2 < Δ.ncard) ∧
      (¬ LogGeneral T.π (range k)ᶜ →
        degree (canonical X.π) < 0 ∧ ¬ Nonempty (X ≅ projectiveLine)) := by
  let := H.flagAction β Γ hΓ
  let h := continuation_of_curve hr hd hi hf ha hl
  let f := pullback.lift π a e ≫ P.base.isoPullback.inv
  have dz : topologicalKrullDim Z = 1 := le_antisymm
    (f.dim_le_of_locallyQuasiFinite.trans hd) ((WithBot.one_le_iff_pos _).mpr pos)
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,-⟩ := A.normal_modification
  obtain ⟨C⟩ := N.exists_isolatedChart e P pos
  obtain ⟨Y⟩ := C.Q.exists_windowCompletion
  obtain ⟨U,j,d,_,hp,hj,_,_,sq,_,_,all⟩ := C.graphs_over_node Y k ek
  have := C.Q.ne
  obtain ⟨G,-⟩ := C.Q.graph_through Y (C.C.inc ≫ j) (Classical.arbitrary C.Q.T.X)
  obtain ⟨hs,eq,-⟩ := all G
  have hg := C.open_over_node G k d sq
  have dx := G.dim_eq.trans (N.curve_patch e C.C C.Q C.inside dz)
  obtain ⟨fg,fin⟩ := WindowCompletion.finite_of_open_curve (G.a ≫ d) hg dx
  have hf' := fin.subset (compl_subset_compl.mpr (G.inside_part C.C.inc j))
  have ht : SNC G.X.T.π ((G.a ≫ d).hom ⁻¹' range k)ᶜ := eq.symm ▸ hs
  have test := C.node_logGeneral_iff G k d sq hs
  refine ⟨G.X.T,G.a ≫ d,G.X.integral,G.X.sm,G.X.proj,dx,fg,
    WindowCompletion.resolves_of_open (D := (range k)ᶜ) _ hg ht,ht,eq.symm ▸ hf',
    eq.symm ▸ C.infinity_nonempty G,
    ?_,?_,?_,fun bad ↦ C.curve_infinity_of_not_big h G dz hs (mt test.mpr bad)⟩
  · intro y hy
    obtain ⟨V,q,hy',hq,orb⟩ := C.represents_on_node h G k d sq y hy
    exact ⟨V,q,hy',hq.1,hq.2.1,hq.2.2.1,orb⟩
  · rw [eq]; exact test.trans (G.X.log_big_iff_degree dx hs hf')
  · rw [eq]; exact C.rational_infinity h G dz
end Curves

/-- A single full-rank system of logarithmic differentials on `Y` suffices.
The quotient can be required to dominate a second prescribed completion `Y₀`.
The RET sheet and the graphs over the normalization are constructed from
that same refinement, not from different existential choices of a positive pair. -/
theorem models_of_ample_forms (Y Y₀ : WindowCompletion B.Q.O) (l : ℕ)
    (forms : letI := H.flagAction β Γ hΓ
             letI := finiteDimensional_real β
             let F := B.frame h
             ∃ (A : Fin (dim Y.T.X) → Y.T.X.Line)
               (ω : ∀ k, (A k).toMod.Hom (logCotangent Y.T.π (F.maxBoundary Y.tori)))
               (x : Y.T.X), LinearIndependent (Y.T.X.Os x) (fun k ↦ ModSh.lineCoeff (ω k) x) ∧
                 LineBundle.IsAmple (∏ k, A k)) :
    letI := H.flagAction β Γ hΓ
    letI := finiteDimensional_real β
    let F := B.frame h
    ComplexWindow M.action (p ⁻¹ᵁ M.O) ∧
      ∃ (X : WindowCompletion B.Q.O) (q : X.T ⟶ Y.T) (q₀ : X.T ⟶ Y₀.T)
        (ρ : F.Restriction) (D' : ρ.Twisted X (logCanonical X.T.π (F.maxBoundary X.tori)) l)
        (T : SchFT ℂ) (j : (M.complex e).obj ⟶ T) (s : Finset (B.Q.Graph X (B.C.inc ≫ j))),
        X.j ≫ q = Y.j ∧ X.j ≫ q₀ = Y₀.j ∧ Big (canonical D'.B.Z.π) ∧
        IsProjective T.π ∧ IsOpenImmersion j.hom ∧ DenseRange j.hom ∧
        (∀ y ∈ closure (range (B.C.inc ≫ j).hom), ∃ G ∈ s, y ∈ range G.a.hom) ∧
        ∀ G ∈ s, let E := G.d.hom ⁻¹' F.maxBoundary X.tori
                 E ⊆ (G.a.hom ⁻¹' range j.hom)ᶜ ∧ SNC G.X.T.π E ∧
                 Big (logCanonical G.X.T.π E) ∧ SNC G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ ∧
                 Big (logCanonical G.X.T.π (G.a.hom ⁻¹' range j.hom)ᶜ) ∧
                 LogGeneral (G.a.hom.imageι ≫ T.π) (G.a.hom.imageι ⁻¹' (range j.hom)ᶜ) := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  let F := B.frame h
  obtain ⟨A,ω,x,hi,ha⟩ := forms
  have hb := F.big_of_ample_forms Y ω hi ha
  obtain ⟨ρ⟩ := F.has_restriction
  obtain ⟨X,q,q₀,D',sq,sq₀,_,hx,hcan⟩ := F.sheet_over_graph ρ Y hb Y₀.j l
  obtain ⟨T,j,s,hp,ho,hd,hc,_,hinf⟩ := B.graph_models X
  refine ⟨M.window_of_hasSheet e B.C B.Q ρ ?_,X,q,q₀,ρ,D',T,j,s,sq,sq₀,hcan,hp,ho,hd,hc,?_⟩
  · exact ⟨D'.q,D'.A,D'.π,D'.real,D'.B.C,D'.B.Z,D'.B.irr,D'.B.smooth,D'.B.integral,
      D'.B.proj,D'.B.v,D'.B.w,D'.B.op,D'.B.inc,D'.B.dense,hcan⟩
  · intro G _
    obtain ⟨_,hoff,hs⟩ := B.boundary_on_normalization h G
    have : IsOpenImmersion (B.C.inc ≫ j).hom := by
      change IsOpenImmersion (B.C.e.hom ≫ j.hom); infer_instance
    have big := F.big_on_graph_of_subset G hx (hinf G) hoff
      (compl_subset_compl.mpr (G.inside_part B.C.inc j))
    exact ⟨hoff,hs,F.big_on_atlas_graph G hx,hinf G,big,
      (G.logGeneral_image_iff (D := (range j.hom)ᶜ) (hinf G)).mpr big⟩

/-- Send the same differential data all the way back to the prescribed
integral compactification. Neither a family of graphs nor positivity on
any modification of the node is required as input. -/
theorem node_of_ample_forms (Y : WindowCompletion B.Q.O)
    (forms : letI := H.flagAction β Γ hΓ
             letI := finiteDimensional_real β
             let F := B.frame h
             ∃ (A : Fin (dim Y.T.X) → Y.T.X.Line)
               (ω : ∀ k, (A k).toMod.Hom (logCotangent Y.T.π (F.maxBoundary Y.tori)))
               (x : Y.T.X), LinearIndependent (Y.T.X.Os x) (fun k ↦ ModSh.lineCoeff (ω k) x) ∧
                 LineBundle.IsAmple (∏ k, A k))
    {T : SchFT ℂ} [IsIntegral T.X] [IsProjective T.π]
    (k : Z ⟶ T.X) [IsOpenImmersion k] (ek : k ≫ T.π = π) :
    ComplexWindow M.action (p ⁻¹ᵁ M.O) ∧ LogGeneral T.π (range k)ᶜ := by
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  obtain ⟨hw,X,_,_,_,_,U,j,s,_,_,_,_,hj,_,cover,all⟩ := B.models_of_ample_forms h Y Y 0 forms
  have := B.Q.ne
  let x := B.Q.v.hom (Classical.arbitrary B.Q.T.X)
  obtain ⟨G,hg,-⟩ := cover _ (subset_closure (mem_range_self x))
  obtain ⟨_,_,_,hs,hb,-⟩ := all G hg
  exact ⟨hw,(B.compare_node G hs k ek).mpr hb⟩

end IsolatedChart
end Positive.Whole.NormalModification

#print axioms Positive.Active.WindowCompletion.over_open
#print axioms Positive.Active.WindowCompletion.snc_of_principal
#print axioms Positive.Active.WindowCompletion.snc_at_infinity
#print axioms Positive.Active.WindowCompletion.inverse_snc
#print axioms Positive.Active.WindowCompletion.extend_over
#print axioms Positive.Active.WindowCompletion.over_model_subset
#print axioms Positive.Active.WindowCompletion.big_inverse_iff
#print axioms Positive.Active.WindowCompletion.big_infinity_iff
#print axioms Positive.Active.WindowCompletion.resolves_of_open
#print axioms Positive.Active.WindowCompletion.birat_to_image
#print axioms Positive.Active.WindowCompletion.resolves_to_image
#print axioms Positive.Active.WindowCompletion.logGeneral_to_image_iff
#print axioms Positive.Active.FinitePatch.atlas_closure
#print axioms Positive.Active.FinitePatch.graph_through
#print axioms Positive.Active.FinitePatch.Graph.cartesian
#print axioms Positive.Active.FinitePatch.Graph.resolution
#print axioms Positive.Active.FinitePatch.Graph.birat_image
#print axioms Positive.Active.FinitePatch.Graph.resolves_image
#print axioms Positive.Active.FinitePatch.Graph.logGeneral_image_iff
#print axioms Positive.Active.FinitePatch.Graph.infinity_nonempty
#print axioms Positive.Active.FinitePatch.Graph.finite_of_curve
#print axioms Positive.Active.FinitePatch.graphs_cover
#print axioms Positive.Active.SelectedFrame.inverse_maxBoundary
#print axioms Positive.Active.SelectedFrame.maxBoundary_discrepancy
#print axioms Positive.Active.SelectedFrame.big_on_refinement
#print axioms Positive.Active.SelectedFrame.canonical_on_twist
#print axioms Positive.Active.SelectedFrame.sheet_over_graph
#print axioms Positive.Active.SelectedFrame.represents_over_atlas
#print axioms Positive.Active.SelectedFrame.maxBoundary_off_atlas
#print axioms Positive.Active.SelectedFrame.graph_snc
#print axioms Positive.Active.SelectedFrame.big_on_graph_of_subset
#print axioms Positive.Active.SelectedFrame.big_on_atlas_graph
#print axioms Positive.Active.SelectedFrame.big_of_ample_forms
#print axioms Positive.Whole.NormalModification.compactify_over
#print axioms Positive.Whole.NormalModification.exists_isolatedChart
#print axioms Positive.Whole.NormalModification.IsolatedChart.period_iff
#print axioms Positive.Whole.NormalModification.IsolatedChart.graph_models
#print axioms Positive.Whole.NormalModification.IsolatedChart.open_over_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.node_image_iff
#print axioms Positive.Whole.NormalModification.IsolatedChart.node_logGeneral_iff
#print axioms Positive.Whole.NormalModification.IsolatedChart.graphs_over_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.objects_on_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.compare_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.node_invariant
#print axioms Positive.Whole.NormalModification.IsolatedChart.represents_on_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.represents_on_normalization
#print axioms Positive.Whole.NormalModification.IsolatedChart.boundary_on_normalization
#print axioms Positive.Whole.NormalModification.IsolatedChart.infinity_nonempty
#print axioms Positive.Whole.NormalModification.IsolatedChart.rational_infinity
#print axioms Positive.Whole.NormalModification.IsolatedChart.curve_infinity_of_not_big
#print axioms Positive.Whole.NormalModification.IsolatedChart.models_of_curve
#print axioms Positive.Whole.NormalModification.IsolatedChart.models_of_ample_forms
#print axioms Positive.Active.WindowCompletion.finite_of_open_curve
#print axioms Positive.Active.WindowCompletion.log_big_iff_degree
#print axioms Positive.Whole.NormalModification.IsolatedChart.curve_over_node
#print axioms Positive.Whole.NormalModification.IsolatedChart.node_of_ample_forms
#print axioms Positive.Active.WindowCompletion.inverse_snc_of_off
#print axioms Positive.Active.FinitePatch.Graph.over_component
#print axioms Positive.Active.FinitePatch.Graph.over_part
#print axioms Positive.Active.FinitePatch.Graph.inside_part
#print axioms Positive.Active.FinitePatch.Graph.open_on_window
#print axioms Positive.Active.FinitePatch.Graph.dim_eq
#print axioms Positive.Active.SelectedFrame.badSupport_off_atlas
#print axioms Positive.Active.SelectedFrame.fixed_in_chart
#print axioms Positive.Active.SelectedFrame.misses_maxBoundary
#print axioms Positive.Whole.NormalModification.IsolatedChart.immersed
#print axioms Positive.Whole.NormalModification.IsolatedChart.frame
#print axioms Positive.Whole.NormalModification.IsolatedChart.frame_orbits

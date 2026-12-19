import HiggsFibreGrowth
import LogDifferential
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

/-! # §4.3. Pullback from one logarithmic model to active divisors -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}

/-- A single line and exponent per target suffice. The identity on the log
cotangent bundle gives the contraction, including its point of detection. -/
theorem RankSections.of_log_pullback
    (data : ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom → SNC Y.π (Set.range j.hom)ᶜ →
      ∃ (H : Y.X.Line) (l : ℕ), Big H ∧ 0 < l ∧
        Higgs.OnModels j (AtlasArc B hf h j) fun _Z _ μ D =>
          Eff (logCanonical (μ.hom ≫ Y.π) D ^ l / μ.hom.lineMap H)) :
    RankSections B hf h := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨H,l,hbig,hl,d⟩ := data Y j hd ⟨ι,I,hs,he⟩
  refine ⟨Unit,inferInstance,fun _ => H,fun _ _ => l,dim Y.X + 1,?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  have hq := (d A ρ Z w μ hr hc pb hdim P).qEff
  have hn := (Higgs.sncn_of_dim P.crossings).logCot
  rw [hdim] at hn
  let N := logCotangent (μ.hom ≫ Y.π) P.divisor
  let ω : N.Hom N := .id N
  let D := Higgs.Grading.last (Higgs.scalarArrow ω hn)
  obtain ⟨x,_⟩ := SFT.exists_ratPt_mem (X := Z) (Set.univ_nonempty (α := Z.X))
    isOpen_univ.isLocallyClosed
  have hsur : Function.Surjective (D.contraction x.val.support) := fun v =>
    ⟨_,Higgs.scalarArrow_contract ω hn _ v⟩
  refine ⟨(),N,D,hbig,trivial,le_rfl,?_,⟨x.val,D.detects_of_stalk x.val hsur⟩,
    Or.inr (Or.inl (Nat.one_mul _).le)⟩
  apply Higgs.Grading.TwistedSections.of_qEff (a := l) (b := 1) _ hl Nat.one_pos (by simp)
  rw [pow_one, div_eq_mul_inv]
  rw [div_eq_mul_inv] at hq
  have e := (Higgs.sncn_of_dim P.crossings).logCanonical_iso
  exact (((Higgs.scalarArrow_det ω hn).pow _).mul (.refl _)).qEff_iff.mpr
    (((e.pow l).mul (.refl _)).qEff_iff.mp hq)

namespace LogPullback
variable {A Y Z T G : SchFT ℂ}

/-- Logarithmic Jacobian for an inclusion of supports. Its nonvanishing
is witnessed over the common étale open. -/
theorem eff_of_support {Y Z : Scheme.{0}} {π : Y ⟶ Sp ℂ} {τ : Z ⟶ Sp ℂ}
    [Smooth π] [Smooth τ] [PreconnectedSpace Y] [PreconnectedSpace Z]
    {D : Set Y} {C : Set Z} (g : Z ⟶ Y) (e : g ≫ π = τ)
    (hd : NC π D) (hc : NC τ C) (hs : g ⁻¹' D ⊆ C)
    (he : ∃ x, g.EtaleAt x ∧ x ∉ C) :
    Eff (logCanonical τ C / g.lineMap (logCanonical π D)) := by
  subst τ
  obtain ⟨x,hx,ho⟩ := he
  obtain ⟨n,hn⟩ := constRdim π
  obtain ⟨m,hm⟩ := constRdim (g ≫ π)
  have h : SmoothN π n := ⟨inferInstance,hn⟩
  obtain ⟨z,c⟩ := h.exists_chart (g x)
  have heq : m = n := (hm x).symm.trans ((c.precomp hx).rdim.trans (by simp))
  subst m
  have a : NCN π D n := ⟨hd,h⟩
  have b : NCN (g ≫ π) C n := ⟨hc,inferInstance,hm⟩
  obtain ⟨t, ht, eq⟩ := a.exists_discrepancy b (p := g) rfl (fun _ h' h'' => h' (hs h''))
  refine ⟨t,ht,x,?_⟩
  have hu := ((isUnit_boundarySection hc.isClosed hc.isCartier).mpr ho).mul
    (a.dim.isUnit_jacobian b.dim (p := g) rfl hx)
  rw [← Pi.mul_apply, ← eq, Pi.mul_apply] at hu
  exact (IsUnit.mul_iff.mp hu).2

/-- Resolve the graph of two maps simultaneously, retaining the original open. -/
theorem graph [IrreducibleSpace A.X] [Smooth A.π] [IsQuasiProjective A.π]
    [IsProjective Z.π] [IsProjective T.π] (w : A ⟶ Z) (g : A ⟶ T) :
    ∃ (W : SchFT ℂ) (k : A ⟶ W) (p : W ⟶ Z) (q : W ⟶ T),
      IsOpenImmersion k.hom ∧ DenseRange k.hom ∧ IsIntegral W.X ∧ IsProjective W.π ∧
      k ≫ p = w ∧ k ≫ q = g := by
  let a := pullback.fst Z.π T.π
  let b := pullback.snd Z.π T.π
  have hπ : a ≫ Z.π = b ≫ T.π := pullback.condition
  have : IsProjective (a ≫ Z.π) := IsProjective.comp _ _
  have : IsSFT (a ≫ Z.π) := by infer_instance
  let V : SchFT ℂ := ⟨_,a ≫ Z.π⟩
  let v := pullback.lift w.hom g.hom (w.over.trans g.over.symm)
  have va : v ≫ a = w.hom := pullback.lift_fst ..
  have vb : v ≫ b = g.hom := pullback.lift_snd ..
  let r : A ⟶ V := ⟨v,by change v ≫ a ≫ Z.π = _; rw [← Category.assoc, va, w.over]⟩
  have : IsProjective V.π := inferInstanceAs (IsProjective (a ≫ Z.π))
  obtain ⟨W,k,m,e,hk,hd,hW,_,hp,_,_⟩ := relative_pair r
  let p : W ⟶ Z := ⟨m.hom ≫ a, (Category.assoc ..).trans m.over⟩
  let q : W ⟶ T := ⟨m.hom ≫ b, by rw [Category.assoc, ← hπ]; exact m.over⟩
  have ee : k.hom ≫ m.hom = v := congrArg SFT.Hom.hom e
  refine ⟨W,k,p,q,hk,hd,hW,hp,?_,?_⟩
  · apply SFT.Hom.ext
    change k.hom ≫ m.hom ≫ a = w.hom
    rw [← Category.assoc,ee,va]
  · apply SFT.Hom.ext
    change k.hom ≫ m.hom ≫ b = g.hom
    rw [← Category.assoc,ee,vb]

/-- Avoid intersections of distinct components, keeping every height-one point. -/
theorem good_open {μ : Z ⟶ Y} {D : Set Y.X} {test : Arc μ D → Prop}
    [IsIntegral Z.X] (P : Split μ D test) :
    ∃ V : Z.X.Opens, (∀ x, μ.hom x ∉ D → x ∈ V) ∧
      (∀ x : Z.X, IsDiscreteValuationRing (Z.X.presheaf.stalk x) → x ∈ V) ∧
      ∀ x ∈ V, ∀ i j, x ∈ (P.J i).support → x ∈ (P.J j).support → i = j := by
  let V : Set Z.X := ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
    ((P.J i).support ∩ (P.J j).support : Set Z.X)ᶜ
  have ho : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      ((P.J i).support.isClosed.inter (P.J j).support.isClosed).isOpen_compl
  refine ⟨⟨V,ho⟩,fun x hx => Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun _ =>
    Set.mem_iInter.mpr fun _ h => hx ((P.support x).mpr ⟨i,h.1⟩),?_,?_⟩
  · intro x hx
    have ht : Order.coheight x = 1 := by
      have he := ringKrullDim_stalk_eq_coheight x
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at he
      exact_mod_cast he.symm
    have lab := P.hs.cartierLabels P.irred
    refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j =>
      Set.mem_iInter.mpr fun hij h => hij (lab.injective ?_)
    exact (lab.eq_of_mem ht h.1).symm.trans (lab.eq_of_mem ht h.2)
  · intro x hx i j hi hj
    exact not_ne_iff.mp fun hn => Set.mem_iInter.mp (Set.mem_iInter.mp
      (Set.mem_iInter.mp (show x ∈ V from hx) i) j) hn ⟨hi,hj⟩

/-- Restrict the graph over the isomorphism locus and discard the crossings.
This gives a genuine morphism on an open containing all the DVR points. -/
theorem large_lift [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    [IsProjective G.π] [IrreducibleSpace A.X]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (hd : DenseRange w.hom) (g : A ⟶ G)
    (V : Z.X.Opens) (hw : Set.range w.hom ⊆ V)
    (hv : ∀ x : Z.X, IsDiscreteValuationRing (Z.X.presheaf.stalk x) → x ∈ V) :
    ∃ (U : SchFT ℂ) (u : U ⟶ Z) (v : A ⟶ U) (b : U ⟶ G), IsOpenImmersion u.hom ∧
      IsOpenImmersion v.hom ∧ v ≫ u = w ∧ v ≫ b = g ∧ Set.range u.hom ⊆ V ∧
      ∀ x : Z.X, IsDiscreteValuationRing (Z.X.presheaf.stalk x) → x ∈ Set.range u.hom := by
  have : Smooth A.π := by rw [← w.over]; infer_instance
  have := IsProjective.isQuasiProjective Z.π
  have : IsQuasiProjective w.hom := IsQuasiProjective.of_isImmersion _
  have : IsQuasiProjective A.π := by rw [← w.over]; infer_instance
  obtain ⟨W,k,p,q,hk,dk,hW,hp,ep,eq⟩ := graph w g
  have : IsDominant w.hom := ⟨hd⟩
  have : IsDominant k.hom := ⟨dk⟩
  have : IsProper (p.hom ≫ Z.π) := by rw [p.over]; exact IsProjective.isProper _
  have : IsProper p.hom := .of_comp _ Z.π
  have e : k.hom ≫ p.hom = w.hom := congrArg SFT.Hom.hom ep
  have hb : Birat p.hom := Birat.of_dominant_section e
  let M := isoLocus p.hom ⊓ V
  have hi : IsIso (p.hom ∣_ M) := isIso_restrict_iff.mpr inf_le_left
  let F := p.hom ⁻¹ᵁ M
  have : IsSFT (F.ι ≫ W.π) := by constructor
  let U : SchFT ℂ := ⟨_,F.ι ≫ W.π⟩
  let i : U ⟶ W := ⟨F.ι,rfl⟩
  have hsub : Set.range k.hom ⊆ Set.range F.ι := by
    rw [F.range_ι]
    rintro _ ⟨x,rfl⟩
    change p.hom (k.hom x) ∈ M
    rw [← Scheme.Hom.comp_apply,e]
    exact ⟨range_subset_isoLocus_of_dominant_section e ⟨x,rfl⟩,hw ⟨x,rfl⟩⟩
  let m := IsOpenImmersion.lift F.ι k.hom hsub
  have em : m ≫ F.ι = k.hom := IsOpenImmersion.lift_fac ..
  let v : A ⟶ U := ⟨m,by change m ≫ F.ι ≫ W.π = _; rw [← Category.assoc,em,k.over]⟩
  have vi : v ≫ i = k := SFT.Hom.ext em
  have : IsOpenImmersion (m ≫ F.ι) := by rw [em]; infer_instance
  have hu : F.ι ≫ p.hom = (p.hom ∣_ M) ≫ M.ι := (morphismRestrict_ι ..).symm
  refine ⟨U,i ≫ p,v,i ≫ q,?_,IsOpenImmersion.of_comp m F.ι,by rw [← Category.assoc,vi,ep],
    by rw [← Category.assoc,vi,eq],?_,?_⟩
  · change IsOpenImmersion (F.ι ≫ p.hom)
    rw [hu]; infer_instance
  · rintro _ ⟨x,rfl⟩
    exact x.2.2
  · intro x hx
    have hm : x ∈ M := ⟨hb.mem_isoLocus_of_valuationRing x,hv x hx⟩
    obtain ⟨y,hy⟩ := (p.hom ∣_ M).surjective ⟨x,hm⟩
    change x ∈ Set.range (F.ι ≫ p.hom)
    rw [hu]
    exact ⟨y,congrArg M.ι hy⟩

/-- A test on just one pair. A loop fixing the atlas frames may have a
holomorphic filling in `T`, but its centre must avoid the pole set `D`.
The orders of contact are unrestricted, including at crossings in `T`. -/
def DiscTest (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) (j₀ : O ⟶ T) (D : Set T.X) : Prop :=
  ∀ (r : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured r))
    (hs : 0 < s) (hsr : s < r), B.FixedLoop hf h (.mk (transverseCircle hl hs hsr)) →
      ∀ d : ℂ → T.ratPt, HolAt d 0 → (j₀.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] d →
        (d 0).val.support ∉ D

variable {U : SchFT ℂ} {ρ : A ⟶ O} {w : A ⟶ Z} {j : O ⟶ Y} {μ : Z ⟶ Y}
    {j₀ : O ⟶ T} {D : Set T.X}

open Scheme.IdealSheafData in
/-- Realize a single transverse arc at a *prescribed* complex point. -/
theorem arc_at {E' : Set Y.X} {test : Arc μ E' → Prop} (hd : NC Y.π E')
    (P : Split μ E' test) (x : Z.ratPt) {i : Fin P.n}
    (hx : x.val.support ∈ (P.J i).support)
    (hV : ∀ l, l ≠ i → x.val.support ∉ (P.J l).support) :
    ∃ b : Arc μ E', Single P.J i b ∧ b.p 0 = x.val := by
  have hZ : Z.π.SNC P.J := μ.over ▸ P.hs
  obtain ⟨p,t,hp,h0,ho,ht,ht',heq⟩ := coordinate_arc hZ i hx
  have hI : boundaryIdeal (μ.hom ⁻¹' E') = ∏ l, P.J l := boundaryIdeal_eq_prod P.hs P.support
  have hi : (boundaryIdeal (μ.hom ⁻¹' E')).stalk x.val.support = Ideal.span {t x.val.support} := by
    rw [hI,stalk_prod,Finset.prod_eq_single i]
    · exact ht'
    · intro l _ hl
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hV l hl ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  obtain ⟨g,_,hg⟩ := hd.isCartier.exists_stalk (μ.hom x.val.support)
  obtain ⟨a,ha,hag⟩ := Y.X.exists_regAt g
  rw [← hag] at hg
  have hbase : ∀ᶠ z in 𝓝 (0 : ℂ), Z.π.pt (p z) = Sp.pt (RingHom.id ℂ) :=
    ho.mono fun z hz => hz.trans x.property
  have hit := (P.support _).mpr ⟨i,hx⟩
  rw [← h0] at ht hi hit ha hg hx hV
  exact ⟨⟨p,hp,hbase,hit,t,ht,hi,heq,a,ha,hg⟩,⟨hx,hV⟩,h0⟩

private theorem lift_germ (u : U ⟶ Z) [IsOpenImmersion u.hom] {E' : Set Y.X}
    (b : Arc μ E') (x : U.ratPt) (e : b.p 0 = (u.pt x).val) :
    ∃ d : ℂ → U.ratPt, HolAt d 0 ∧ d 0 = x ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (u.pt (d z)).val = b.p z := by
  classical
  let r (z : ℂ) : Z.ratPt := if h : Z.π.pt (b.p z) = Sp.pt (RingHom.id ℂ) then
    ⟨b.p z,h⟩ else u.pt x
  have eq : ∀ᶠ z in 𝓝 (0 : ℂ), (r z).val = b.p z := by
    filter_upwards [b.basePoint] with z hz
    simp [r,hz]
  have hr : HolAt r 0 := regAt_subtype.mpr (b.hol.congr (EventuallyEq.symm eq))
  have er : r 0 = u.pt x := Subtype.ext (eq.self_of_nhds.trans e)
  obtain ⟨d,hd,ed⟩ := u.exists_regAt_lift hr ⟨x,er.symm⟩
  refine ⟨d,hd,(u.isOpenEmbedding_pt _).injective (ed.self_of_nhds.trans er),?_⟩
  filter_upwards [ed,eq] with z h₁ h₂
  rw [h₁,h₂]

private theorem near_punctured {s : ℝ} (hs : 0 < s) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ punctured s := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < s := by
    simpa only [Metric.mem_ball,dist_zero_right] using
      (Metric.eventually_nhds_iff_ball.mpr ⟨s,hs,fun _ h => h⟩ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 s)
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with z hz h using ⟨hz,h⟩

/-- Transport the actual punctured disc to the fixed compactification through
an extension defined near its centre. The original circle and atlas word stay unchanged. -/
theorem DiscTest.avoids [IsOpenImmersion j.hom] [IsOpenImmersion w.hom]
    (test : DiscTest B hf h j₀ D) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (u : U ⟶ Z) [IsOpenImmersion u.hom] (v : A ⟶ U) (a : U ⟶ T)
    (vu : v ≫ u = w) (va : v ≫ a = ρ ≫ j₀)
    (b : Arc μ (Set.range j.hom)ᶜ) (x : U.ratPt) (e : b.p 0 = (u.pt x).val)
    (ht : AtlasArc B hf h j b) : a.hom x.val.support ∉ D := by
  obtain ⟨r,l,s,hl,hs,hsr,hp,fix⟩ := ht
  obtain ⟨d,hd,h0,ed⟩ := lift_germ u b x e
  have hc := test r l s hl hs hsr fix (a.pt ∘ d) ((a.regAt_pt _).comp hd)
  have hr : μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range w.hom)ᶜ := by
    rw [Set.preimage_compl,range_fst_of_isPullback pb.flip]
  obtain ⟨r',k,hr',_,hk⟩ := b.punctured_lift w hr
  have hu : v.hom ≫ u.hom = w.hom := congrArg SFT.Hom.hom vu
  have ha : v.hom ≫ a.hom = ρ.hom ≫ j₀.hom := congrArg SFT.Hom.hom va
  have he : (j₀.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] (a.pt ∘ d) := by
    filter_upwards [near_punctured (hs.trans hsr),near_punctured hr',
      ed.filter_mono nhdsWithin_le_nhds] with z hz hz' hdz
    have hv : v.hom.pt (k z).val = (d z).val := by
      apply u.hom.pt_injective
      rw [← Scheme.pt.pt_comp,hu]
      exact (hk z hz').trans hdz.symm
    have hj : (l z).val = ρ.hom.pt (k z).val := by
      apply j.hom.pt_injective
      rw [← Scheme.pt.pt_comp, pb.w, Scheme.pt.pt_comp]
      exact (hp z hz).trans (congrArg μ.hom.pt (hk z hz').symm)
    apply Subtype.ext
    change j₀.hom.pt (l z).val = a.hom.pt (d z).val
    rw [hj,← hv,← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,ha]
  have hn := hc he
  change (a.hom.pt (d 0).val).support ∉ D at hn
  rwa [h0,Scheme.pt.support_pt] at hn

/-- On the large open, every pole lies on a retained branch. To find the
required arc it suffices to test a complex point of a locally closed set. -/
theorem DiscTest.support [IsOpenImmersion j.hom] [IsOpenImmersion w.hom]
    (test : DiscTest B hf h j₀ D) (hD : IsClosed D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ)
    (hj : NC Y.π (Set.range j.hom)ᶜ) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (P : Split μ (Set.range j.hom)ᶜ (AtlasArc B hf h j))
    (u : U ⟶ Z) [IsOpenImmersion u.hom] (v : A ⟶ U) (a : U ⟶ T)
    (vu : v ≫ u = w) (va : v ≫ a = ρ ≫ j₀)
    (one : ∀ x ∈ Set.range u.hom, ∀ i j, x ∈ (P.J i).support → x ∈ (P.J j).support → i = j) :
    a.hom ⁻¹' D ⊆ u.hom ⁻¹' P.divisor := by
  by_contra bad
  have hn : (a.hom ⁻¹' D ∩ (u.hom ⁻¹' P.divisor)ᶜ).Nonempty := by
    obtain ⟨x,hx,hy⟩ := Set.not_subset.mp bad
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := SFT.exists_ratPt_mem (X := U) hn
    ((hD.preimage a.hom.continuous).isLocallyClosed.inter
      (P.crossings.nc.isClosed.preimage u.hom.continuous).isOpen_compl.isLocallyClosed)
  have hit : μ.hom (u.hom x.val.support) ∈ (Set.range j.hom)ᶜ := by
    intro he
    have hw : u.hom x.val.support ∈ Set.range w.hom := by
      rw [range_fst_of_isPullback pb.flip]; exact he
    obtain ⟨y,ey⟩ := hw
    have eu : v.hom y = x.val.support := by
      apply u.hom.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply,show v.hom ≫ u.hom = w.hom from congrArg SFT.Hom.hom vu,ey]
    apply hoff hx
    refine ⟨ρ.hom y,?_⟩
    rw [← Scheme.Hom.comp_apply,← show v.hom ≫ a.hom = ρ.hom ≫ j₀.hom from congrArg SFT.Hom.hom va,
      Scheme.Hom.comp_apply,eu]
  obtain ⟨i,hi⟩ := (P.support _).mp hit
  have hu : (u.pt x).val.support = u.hom x.val.support := Scheme.pt.support_pt ..
  have hi' : (u.pt x).val.support ∈ (P.J i).support := hu.symm ▸ hi
  have single : ∀ l, l ≠ i → (u.pt x).val.support ∉ (P.J l).support := by
    rw [hu]
    exact fun l hl h' => hl (one _ (Set.mem_range_self _) l i h' hi)
  obtain ⟨b,hb,h0⟩ := arc_at hj P (u.pt x) hi' single
  have nsel : i ∉ P.selected := fun h => hy ⟨⟨i,h⟩,hi⟩
  exact test.avoids pb u v a vu va b x h0 ((P.omitted i nsel).2 b hb) hx

/-- Transfer a single section on the graph of the two compactifications to
every covering model. Finiteness of the cover and a bound on its degree
are unnecessary. No logarithmic comparison on the model is assumed. -/
theorem DiscTest.eff [Smooth T.π] [IsIntegral T.X] [IsOpenImmersion j₀.hom]
    [IsOpenImmersion j.hom] [IsProjective G.π] [IsIntegral G.X]
    [IsIntegral O.X] [IrreducibleSpace A.X] [Etale ρ.hom]
    [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π] [IsOpenImmersion w.hom]
    (test : DiscTest B hf h j₀ D) (hD : NC T.π D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ)
    (hj : NC Y.π (Set.range j.hom)ᶜ)
    (i : O ⟶ G) (p : G ⟶ Y) (q : G ⟶ T) (hi : DenseRange i.hom)
    (ip : i ≫ p = j) (iq : i ≫ q = j₀)
    (hw : DenseRange w.hom) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (P : Split μ (Set.range j.hom)ᶜ (AtlasArc B hf h j))
    {l : ℕ} {H : Y.X.Line}
    (sec : Eff (q.hom.lineMap (logCanonical T.π D) ^ l / p.hom.lineMap H)) :
    Eff (logCanonical (μ.hom ≫ Y.π) P.divisor ^ l / μ.hom.lineMap H) := by
  obtain ⟨V,hV,hcod,one⟩ := good_open P
  have hwo (x : A.X) : μ.hom (w.hom x) ∉ (Set.range j.hom)ᶜ := by
    rw [← Scheme.Hom.comp_apply,← pb.w,Scheme.Hom.comp_apply]
    exact fun h' => h' (Set.mem_range_self _)
  have hsub : Set.range w.hom ⊆ V := by
    rintro _ ⟨x,rfl⟩; exact hV _ (hwo x)
  obtain ⟨U,u,v,b,hu,hv,vu,vb,sub,hdvr⟩ := large_lift w hw (ρ ≫ i) V hsub hcod
  have hq : v ≫ b ≫ q = ρ ≫ j₀ := by rw [← Category.assoc,vb,Category.assoc,iq]
  have hs := test.support hD.isClosed hoff hj pb P u v (b ≫ q) vu hq
    (fun x hx => one x (sub hx))
  have eu : v.hom ≫ u.hom = w.hom := congrArg SFT.Hom.hom vu
  have eb : v.hom ≫ b.hom = ρ.hom ≫ i.hom := congrArg SFT.Hom.hom vb
  have ep : i.hom ≫ p.hom = j.hom := congrArg SFT.Hom.hom ip
  have eq : v.hom ≫ b.hom ≫ q.hom = ρ.hom ≫ j₀.hom := congrArg SFT.Hom.hom hq
  have : Nonempty U.X := Nonempty.map v.hom (inferInstance : Nonempty A.X)
  have := isIntegral_of_isOpenImmersion u.hom
  have : IsDominant w.hom := ⟨hw⟩
  have : IsDominant (v.hom ≫ u.hom) := by rw [eu]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion v.hom u.hom
  have comm : b.hom ≫ p.hom = u.hom ≫ μ.hom := by
    apply ext_of_isDominant_of_isSeparated Y.π _ v.hom
    · rw [← Category.assoc,eb,Category.assoc,ep,← Category.assoc,eu,pb.w]
    · rw [Category.assoc,p.over,b.over,Category.assoc,μ.over,u.over]
  obtain ⟨x⟩ := (inferInstance : Nonempty A.X)
  have : IsDominant ρ.hom := dominant_of_etale_point ⟨x,ρ.hom.etaleAt x⟩
  have : IsDominant i.hom := ⟨hi⟩
  have : IsDominant (v.hom ≫ b.hom) := by rw [eb]; infer_instance
  have := IsDominant.of_comp v.hom b.hom
  have : Etale (v.hom ≫ b.hom ≫ q.hom) := by rw [eq]; infer_instance
  have he : ∃ y, (b.hom ≫ q.hom).EtaleAt y ∧ y ∉ u.hom ⁻¹' P.divisor := by
    refine ⟨v.hom x,((v.hom ≫ b.hom ≫ q.hom).etaleAt x).of_open,fun h' => hwo x (P.subset ?_)⟩
    rw [← eu,Scheme.Hom.comp_apply]; exact h'
  have hz := P.crossings.smooth
  have eπ : (b.hom ≫ q.hom) ≫ T.π = u.hom ≫ μ.hom ≫ Y.π := by
    rw [Category.assoc,q.over,b.over,μ.over,u.over]
  have heff := eff_of_support (b.hom ≫ q.hom) eπ hD (P.crossings.precomp u.hom).nc hs he
  have hsec := sec.pull b.hom
  rw [map_div,map_pow,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,
    ← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,comm,Scheme.Hom.comp_lineMap u.hom,
    MonoidHom.comp_apply] at hsec
  have hmul := (heff.pow l).mul hsec
  rw [div_pow,div_mul_div_cancel] at hmul
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  apply Eff.of_dvr (normal_of_smooth Z.π) hdvr
  rw [map_div,map_pow,div_eq_mul_inv]
  rw [div_eq_mul_inv] at hmul
  exact (((canonicalSpec.logCanonical_precomp u.hom P.crossings.nc
    (constRdim _)).pow l).mul (.refl _)).eff_iff.mp hmul

/-- Fix any target line before choosing a cover. All sufficiently high powers
work simultaneously for every finite étale cover, resolution and active split. -/
theorem DiscTest.eventually_onModels [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    [IsOpenImmersion j₀.hom] (test : DiscTest B hf h j₀ D) (hd : DenseRange j₀.hom)
    (hD : NC T.π D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ) (hbig : Big (logCanonical T.π D))
    [IsProjective Y.π] [IsOpenImmersion j.hom] (hj : NC Y.π (Set.range j.hom)ᶜ)
    (H : Y.X.Line) : ∀ᶠ l : ℕ in atTop,
      Higgs.OnModels j (AtlasArc B hf h j) fun _Z _ μ C =>
        Eff (logCanonical (μ.hom ≫ Y.π) C ^ l / μ.hom.lineMap H) := by
  have : Nonempty O.X := hd.nonempty
  have := isIntegral_of_isOpenImmersion j₀.hom
  have : Smooth O.π := by rw [← j₀.over]; infer_instance
  have := IsProjective.isQuasiProjective T.π
  have : IsQuasiProjective j₀.hom := IsQuasiProjective.of_isImmersion _
  have : IsQuasiProjective O.π := by rw [← j₀.over]; infer_instance
  obtain ⟨G,i,p,q,hi,di,hG,hp,ip,iq⟩ := graph j j₀
  have : IsDominant i.hom := ⟨di⟩
  have : IsDominant j₀.hom := ⟨hd⟩
  have : IsProper (q.hom ≫ T.π) := by rw [q.over]; exact IsProjective.isProper _
  have : IsProper q.hom := .of_comp _ T.π
  have bq : Birat q.hom := Birat.of_dominant_section
    (show i.hom ≫ q.hom = j₀.hom from congrArg SFT.Hom.hom iq)
  have := QuasiCompact.compactSpace_of_compactSpace T.π
  have := QuasiCompact.compactSpace_of_compactSpace G.π
  filter_upwards [(hbig.pull_birat bq).eventually_eff_div (p.hom.lineMap H)] with l sec
  intro A hA ρ hfin het Z hZ hsm hp' w hw μ hμ hr _ pb _ _ P
  exact test.eff hD hoff hj i p q di ip iq hr pb P sec

end LogPullback
open LogPullback
section SingleModel
variable {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    {j₀ : O ⟶ T} [IsOpenImmersion j₀.hom] {D : Set T.X}

/-- One compactification and a possibly proper subboundary suffice.
The comparison line on each target may be chosen ample. -/
theorem RankSections.of_big_log_model (hd : DenseRange j₀.hom)
    (hD : NC T.π D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ)
    (test : DiscTest B hf h j₀ D) (hbig : Big (logCanonical T.π D)) :
    RankSections B hf h := by
  apply RankSections.of_log_pullback
  intro Y _ _ _ j _ _ hj
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple Y.π
  obtain ⟨l,hl,hs⟩ := ((eventually_gt_atTop 0).and
    (test.eventually_onModels hd hD hoff hbig hj.nc H)).exists
  exact ⟨H,l,hH.big,hl,hs⟩

/-- A nonzero map of positive powers on the fixed compactification suffices.
Both powers, the source line and the map are chosen before all covers. -/
theorem RankSections.of_log_line_map (hd : DenseRange j₀.hom)
    (hD : NC T.π D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ) (test : DiscTest B hf h j₀ D)
    {H : T.X.Line} (hH : Big H) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : (H ^ a).toMod.Hom (logCanonical T.π D ^ b).toMod) (hφ : φ ≠ 0) :
    RankSections B hf h :=
  .of_big_log_model hd hD hoff test (LogDifferential.big_of_power_map hH ha hb φ hφ)

/-- A system of generically independent twisted logarithmic forms needs only
one comparison with a big Hodge line on the chosen compactification. -/
theorem RankSections.of_log_hodge_forms (hd : DenseRange j₀.hom)
    (hD : SNC T.π D) (hoff : D ⊆ (Set.range j₀.hom)ᶜ) (test : DiscTest B hf h j₀ D)
    {H : T.X.Line} (hH : Big H) {K : Fin (dim T.X) → T.X.Line}
    (ω : ∀ i, (K i).toMod.Hom (logCotangent T.π D)) {x : T.X}
    (hi : LinearIndependent (T.X.Os x) (fun i => ModSh.lineCoeff (ω i) x))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : (H ^ a).toMod.Hom ((∏ i, K i) ^ b).toMod) (hφ : φ ≠ 0) :
    RankSections B hf h :=
  .of_big_log_model hd hD.nc hoff test (LogDifferential.big_logCanonical_of_hodge_forms
    (Higgs.sncn_of_dim hD) hH ω hi ha hb φ hφ)

/-- No monodromy test is needed for a compactification of general type. -/
theorem RankSections.of_big_canonical_model (hd : DenseRange j₀.hom)
    (hbig : Big (canonical T.π)) : RankSections B hf h := by
  apply RankSections.of_big_log_model hd (nc_empty T.π) (Set.empty_subset _)
  · exact fun _ _ _ _ _ _ _ _ _ _ h' => h'
  · have e := (LineBundle.Isomorphic.refl (canonical T.π)).mul boundaryLine_empty
    apply e.big_iff.mpr
    rwa [mul_one]

end SingleModel

#print axioms LogPullback.DiscTest.eventually_onModels
#print axioms RankSections.of_big_log_model
#print axioms RankSections.of_log_line_map
#print axioms RankSections.of_log_hodge_forms
#print axioms RankSections.of_big_canonical_model
end Positive.Active
end

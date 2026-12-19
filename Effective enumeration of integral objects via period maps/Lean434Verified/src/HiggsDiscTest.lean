import HiggsLogPullback
import SelectedFrame

/-! # §4.3. Boundary monodromy for a single selected frame system

Compare arbitrary holomorphic fillings, including at crossings, with genuine
normal tori on the chosen compactification. Work with the original system
before any reduction to a finite quotient.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Filter Topology Metric Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
namespace LogPullback
variable {T O : SchFT ℂ} {j : O ⟶ T} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → T.X.IdealSheafData} {n : ℕ}
    {r s : ℝ} {l : ℂ → O.ratPt} {d : ℂ → T.ratPt}

/-- A filling need only agree on a punctured germ. Its given circle, even
outside that germ, transports to a word with every multiplicity positive
in any prescribed normal torus with the indicated ordering of branches. -/
theorem disc_normal_word (hs : T.π.SNCAt (d 0).val.support I)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (I i).support)
    (hl : ContinuousOn l (punctured r)) (hp : 0 < s) (hpr : s < r)
    (hd : HolAt d 0) (hg : (j.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] d)
    (a : Fin n ≃ Scheme.Hom.active (d 0).val.support I)
    {τ : C(Fin n → Circle, O.ratPt)}
    (hτ : IsNormalTorus j I (d 0) (fun i => (a i).val) τ) :
    ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
      LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl hp hpr)))
        (word (axis τ) k) := by
  obtain ⟨w,m,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates (d 0) hs he a
  obtain ⟨R,χ,hR,hχ,hinv⟩ := Arc.snc_slice j rfl hd e hx hz hcomp
  obtain ⟨F⟩ := normalGerm_of_inverse (j := j) (D := I) (y := d 0)
    (l := fun i => (a i).val) (χ := χ) w e hx hz hw heq hR (fun p h => (hinv (0,p) h).1)
  let φ (i : Fin n) (z : ℂ) := (e (d z)).1 i
  have ha (i : Fin n) : AnalyticAt ℂ (φ i) 0 := by
    have hu : HolAt (fun z => (d z).val) 0 := regAt_subtype.mp hd
    have eq : φ i = fun z => (d z).val.eval (w i) := funext fun z => heq (d z) i
    rw [eq]
    exact ((hw i).1.holAt_eval.comp (f := fun z : ℂ => (d z).val) hu).analyticAt
  have h0 (i : Fin n) : φ i 0 = 0 := congrFun hz i
  have hsrc := hd.continuousAt.tendsto.eventually (e.open_source.eventually_mem hx)
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, φ i z ≠ 0 := by
    filter_upwards [hg, hsrc.filter_mono nhdsWithin_le_nhds] with z h hsz
    apply (hcomp (d z) hsz).mp
    exact not_not.mpr ((j.mem_range_analytic_pt (d z)).mp ⟨l z,h⟩)
  have hf (i : Fin n) : analyticOrderAt (φ i) 0 ≠ ⊤ := by
    intro ht
    obtain ⟨z,h,h'⟩ := (hne.and ((analyticOrderAt_eq_top.mp ht).filter_mono
      nhdsWithin_le_nhds)).exists
    exact h i h'
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(e (d z)).1‖ < R :=
    ((e.regAt hx).comp hd).fst.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa only [Function.comp_apply, hz, norm_zero] using hR))
  have lift : ∀ᶠ z in 𝓝[≠] (0 : ℂ), l z = χ (z,fun i => φ i z) := by
    have hrad : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R := Metric.ball_mem_nhds _ hR
    filter_upwards [hg,hne,hsmall.filter_mono nhdsWithin_le_nhds,
      hrad.filter_mono nhdsWithin_le_nhds,hsrc.filter_mono nhdsWithin_le_nhds] with z h hn hb hr hsz
    have hm : (z, (e (d z)).1) ∈ domain n R := ⟨mem_ball_zero_iff.mp hr,
      fun i => ⟨hn i, (pi_norm_lt_iff (x := (e (d z)).1) hR).mp hb i⟩⟩
    apply (j.isOpenEmbedding_pt _).injective
    exact h.trans ((hinv _ hm).1.trans (e.left_inv hsz)).symm
  obtain ⟨D⟩ := exists_orderDisc ha hf hR (fun i => by rw [h0 i,norm_zero]; exact hR)
  refine ⟨fun i => analyticOrderNatAt (φ i) 0,?_,?_⟩
  · intro i
    apply Nat.pos_of_ne_zero
    intro he'
    change analyticOrderNatAt (φ i) 0 = 0 at he'
    exact ((ha i).analyticOrderAt_ne_zero.mpr (h0 i)) (by
      rw [← Nat.cast_analyticOrderNatAt (hf i),he',Nat.cast_zero])
  · obtain ⟨ψ,R',hc,v,hv,⟨F'⟩,rfl⟩ := hτ
    have htor := normalTorus_change_chart hs he a F F' hχ hc (inner n hR).property hv
    exact (LoopTransport.of_orders hl hχ D lift hp hpr (inner n hR).property).trans
      (LoopTransport.of_tori htor _)

/-- Finitely many genuine tori suffice even for unbounded multiplicities.
The centre of every representative still belongs to the desired subboundary.
There are no test tori on strata disjoint from it. -/
structure TorusFamily (j : O ⟶ T) (I : ι → T.X.IdealSheafData) (D : Set T.X) where
  L : Type
  [finite : Finite L]
  k : L → ℕ
  torus : (c : L) → C(Fin (k c) → Circle, O.ratPt)
  genuine : ∀ c, ∃ y : T.ratPt, y.val.support ∈ D ∧
    ∃ a : Fin (k c) ≃ Scheme.Hom.active y.val.support I,
      IsNormalTorus j I y (fun i => (a i).val) (torus c)
  covers : ∀ y : T.ratPt, y.val.support ∈ D → ∃ c,
    ∃ (a : Fin (k c) ≃ Scheme.Hom.active y.val.support I) (t : C(Fin (k c) → Circle, O.ratPt)),
      IsNormalTorus j I y (fun i => (a i).val) t ∧ t.Homotopic (torus c)

variable {D : Set T.X}

/-- Restrict the finite-component argument to representatives that actually
occur over `D`. No constructibility or closedness of `D` is needed. -/
private theorem stratum_tori (hs : T.π.SNC I)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (I i).support)
    (D : Set T.X) (b : Fin n ↪ ι) :
    ∃ s : Set C(Fin n → Circle, O.ratPt), s.Finite ∧
      (∀ t ∈ s, ∃ y : T.ratPt, y.val.support ∈ D ∧
        ∃ a : Fin n ≃ Scheme.Hom.active y.val.support I,
          IsNormalTorus j I y (fun i => (a i).val) t) ∧
      ∀ y : T.ratPt, y.val.support ∈ D → (∀ u, y.val.support ∈ (I u).support ↔ u ∈ range b) →
        ∃ (a : Fin n ≃ Scheme.Hom.active y.val.support I) (t : C(Fin n → Circle, O.ratPt)),
          IsNormalTorus j I y (fun i => (a i).val) t ∧ ∃ q ∈ s, t.Homotopic q := by
  have : Finite ι := hs.finite
  obtain ⟨A,i,hi⟩ := activeStratum I b
  have act (x : A.ratPt) := (hi (i.pt x)).mp ⟨x,rfl⟩
  let a (x : A.ratPt) : Fin n ≃ Scheme.Hom.active (i.pt x).val.support I :=
    Equiv.ofBijective (fun u => ⟨b u,(act x _).mpr ⟨u,rfl⟩⟩) (by
      refine ⟨fun _ _ h => b.injective (congrArg Subtype.val h),fun u => ?_⟩
      obtain ⟨v,hv⟩ := (act x _).mp u.property
      exact ⟨v,Subtype.ext hv⟩)
  have loc (x : A.ratPt) : ∃ t, IsNormalTorus j I (i.pt x) b t ∧
      ∀ᶠ z in 𝓝 x, ∀ q, IsNormalTorus j I (i.pt z) b q → q.Homotopic t := by
    obtain ⟨t,ht,hloc⟩ := locally_normalTorus (hs.sncAt _) he (a x)
    refine ⟨t,ht,?_⟩
    filter_upwards [((i.continuous_pt _).tendsto x).eventually hloc] with z hz
    exact hz fun u => (act z _).mpr ⟨u,rfl⟩
  choose t ht hloc using loc
  let f (x : A.ratPt) := {q : C(Fin n → Circle, O.ratPt) | q.Homotopic (t x)}
  have hc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hloc x] with z hz
    have h := hz _ (ht z)
    exact Set.ext fun q => ⟨fun hq => ContinuousMap.Homotopic.trans hq h,
      fun hq => ContinuousMap.Homotopic.trans hq h.symm⟩
  let F := ZerothHomotopy.lift f (by
    intro x y p
    have h := (hc.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
    simpa using h)
  have := ret_finite_components A
  let U := {x : A.ratPt | (i.pt x).val.support ∈ D}
  have fin : (f '' U).Finite := (Set.finite_range F).subset (by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨ZerothHomotopy.mk x,rfl⟩)
  obtain ⟨V,hV,hfin,himage⟩ := fin.exists_subset_finite_image_eq (f := f) (s := U) Set.Subset.rfl
  refine ⟨t '' V,hfin.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨i.pt x,hV hx,a x,ht x⟩
  · intro y hy ha
    obtain ⟨x,rfl⟩ := (hi y).mpr ha
    obtain ⟨z,hz,h⟩ := show f x ∈ f '' V by rw [himage]; exact ⟨x,hy,rfl⟩
    refine ⟨a x,t x,ht x,t z,⟨z,hz,rfl⟩,?_⟩
    change t x ∈ f z
    rw [h]
    exact ContinuousMap.Homotopic.refl _

/-- Choose the entire finite family before choosing a frame, path, quotient,
contact order or bound on contact orders. -/
theorem TorusFamily.exists_of_snc (hs : T.π.SNC I)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (I i).support)
    (D : Set T.X) : Nonempty (TorusFamily j I D) := by
  classical
  let : Finite ι := hs.finite
  let : Fintype ι := Fintype.ofFinite ι
  let N := Fintype.card ι
  choose s hfin hg hc using fun (r : Fin (N+1)) (b : Fin r.val ↪ ι) => stratum_tori hs he D b
  let (r : Fin (N+1)) (b : Fin r.val ↪ ι) : Finite (s r b) := (hfin r b).to_subtype
  let L := Σ r : Fin (N+1), Σ b : Fin r.val ↪ ι, ↥(s r b)
  refine ⟨⟨L,fun c => c.1.val,fun c => c.2.2.val,
    fun c => hg _ _ _ c.2.2.property,?_⟩⟩
  intro y hy
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active y.val.support I)
  let b : Fin n ↪ ι := ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  have hn : n ≤ N := by simpa [N] using Fintype.card_le_of_injective b b.injective
  let r : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have hb (u) : y.val.support ∈ (I u).support ↔ u ∈ range b := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := e.symm.surjective ⟨u,h⟩
      exact ⟨v,congrArg Subtype.val hv⟩
    · rintro ⟨v,rfl⟩
      exact (e.symm v).property
  obtain ⟨a,t,ht,q,hq,h⟩ := hc r b y hy hb
  exact ⟨⟨r,b,q,hq⟩,a,t,ht,h⟩

/-- All positive integral multi-indices really occur. Use the monomial disc in
normal coordinates and keep the tangential coordinates constant. The lift
agrees with its filling on a punctured neighbourhood of the origin. -/
theorem disc_of_orders {y : T.ratPt} (hs : T.π.SNCAt y.val.support I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support I)
    {τ : C(Fin n → Circle, O.ratPt)} (hτ : IsNormalTorus j I y (fun i => (a i).val) τ)
    (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    ∃ (r : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured r))
      (hp : 0 < s) (hpr : s < r) (d : ℂ → T.ratPt), HolAt d 0 ∧ d 0 = y ∧
      (j.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] d ∧
      LoopTransport (FundamentalGroup.fromPath (.mk (transverseCircle hl hp hpr)))
        (word (axis τ) k) := by
  obtain ⟨w,m,e,hx,hz,hw,heq,hcomp⟩ := Arc.snc_coordinates y hs he a
  have hr : HolAt (fun _ : ℂ => y) 0 := regAt_const
  obtain ⟨R,χ,hR,hχ,hinv⟩ := Arc.snc_slice j rfl hr e hx hz hcomp
  obtain ⟨F⟩ := normalGerm_of_inverse (j := j) (D := I) (y := y)
    (l := fun i => (a i).val) (χ := χ) w e hx hz hw heq hR (fun p h => (hinv (0,p) h).1)
  let φ (i : Fin n) : ℂ → ℂ := id ^ k i
  have ha (i) : AnalyticAt ℂ (φ i) 0 := analyticAt_id.pow _
  have h0 (i) : φ i 0 = 0 := zero_pow (hk i).ne'
  have ho (i) : analyticOrderAt (φ i) 0 = (k i : ENat) := by
    rw [show φ i = (id : ℂ → ℂ) ^ k i from rfl,analyticOrderAt_pow analyticAt_id,
      analyticOrderAt_id,nsmul_eq_mul,mul_one]
  have hf (i) : analyticOrderAt (φ i) 0 ≠ ⊤ := by rw [ho]; simp
  have ho' : (fun i => analyticOrderNatAt (φ i) 0) = k := by
    funext i
    exact_mod_cast (Nat.cast_analyticOrderNatAt (hf i)).trans (ho i)
  obtain ⟨D⟩ := exists_orderDisc ha hf hR (fun i => by rw [h0 i,norm_zero]; exact hR)
  let g := fun z => (fun i => φ i z, (e y).2)
  have hg : HolAt g 0 := (regAt_pi.mpr (fun i => holAt_of_analyticAt (ha i))).prodMk regAt_const
  have hg0 : g 0 = e y := Prod.ext ((funext h0).trans hz.symm) rfl
  let d := e.symm ∘ g
  have hd : HolAt d 0 := (e.symm_regAt (show g 0 ∈ e.target by rw [hg0]; exact e.map_source hx)).comp hg
  have hd0 : d 0 = y := by rw [show d 0 = e.symm (g 0) from rfl,hg0,e.left_inv hx]
  let b := fun z : ℂ => (z,fun i => φ i z)
  have hb : MapsTo b (punctured D.ε) (domain n R) := by
    intro z h
    have hz : z ∈ ball (0 : ℂ) D.ε := mem_ball_zero_iff.mpr h.2
    refine ⟨h.2.trans_le D.le,fun i => ⟨pow_ne_zero (k i) h.1,?_⟩⟩
    change ‖φ i z‖ < R
    rw [D.factor i z hz]
    exact D.small i z z hz hz
  have hc : Continuous b := continuous_id.prodMk (continuous_pi fun i => continuous_id.pow (k i))
  have hl := hχ.comp hc.continuousOn hb
  obtain ⟨s,hp,hpr⟩ := exists_between D.pos
  refine ⟨D.ε,χ ∘ b,s,hl,hp,hpr,d,hd,hd0,?_,?_⟩
  · have hr' : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 D.ε := Metric.ball_mem_nhds _ D.pos
    filter_upwards [self_mem_nhdsWithin,hr'.filter_mono nhdsWithin_le_nhds] with z hn h
    exact (hinv (b z) (hb ⟨hn,mem_ball_zero_iff.mp h⟩)).1
  · obtain ⟨ψ,R',hc',v,hv,⟨F'⟩,rfl⟩ := hτ
    have htor := normalTorus_change_chart hs he a F F' hχ hc' (inner n hR).property hv
    have tr := LoopTransport.of_orders hl hχ D (Eventually.of_forall (fun _ => rfl)) hp hpr
      (inner n hR).property
    rw [ho'] at tr
    exact tr.trans (LoopTransport.of_tori htor k)

section Detection
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    {X E Y G : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [Group G] {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
    {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}
    {v : Y → O.ratPt} {x y : O.ratPt}
    (hv : IsCoveringMap v) (Δ : B.Comparison f L v)

include hv Δ in
/-- Transport the fixed-frame condition without choosing a global base point. -/
theorem fixed_transport {a : FundamentalGroup O.ratPt x} {b : FundamentalGroup O.ratPt y}
    (tr : LoopTransport a b) : B.FixedLoop hf h a.toPath ↔ B.FixedLoop hf h b.toPath := by
  obtain ⟨p,hp⟩ := tr
  have eq : ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm b).toPath = a.toPath := by
    let q := Path.Homotopic.Quotient.mk p
    change q.trans (b.toPath.trans q.symm) = _
    open Path.Homotopic.Quotient in
      rw [← trans_assoc,← hp, trans_assoc, trans_symm, trans_refl]
  rw [B.fixedLoop_iff hf h hv Δ, B.fixedLoop_iff hf h hv Δ,← Window.monodromy_change hv p b,eq]

include hv Δ in
/-- The only boundary tests are on honest tori in the original system. -/
theorem DiscTest.of_torus_words (hs : T.π.SNC I)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (I i).support)
    (A : TorusFamily j I D)
    (nz : ∀ c (k : Fin (A.k c) → ℕ), (∀ i, 0 < k i) →
      ¬ B.FixedLoop hf h (word (axis (A.torus c)) k).toPath) : DiscTest B hf h j D := by
  intro r l s hl hp hpr fix d hd hg hit
  obtain ⟨c,a,t,ht,hom⟩ := A.covers (d 0) hit
  obtain ⟨k,hk,tr⟩ := disc_normal_word (hs.sncAt _) he hl hp hpr hd hg a ht
  exact nz c k hk ((fixed_transport hv Δ (tr.trans (LoopTransport.of_tori hom k))).mp fix)

include hv Δ in
/-- Exact criterion, including the necessity of every positive multi-index. -/
theorem discTest_iff_torus_words (hs : T.π.SNC I)
    (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (I i).support)
    (A : TorusFamily j I D) : DiscTest B hf h j D ↔
      ∀ c (k : Fin (A.k c) → ℕ), (∀ i, 0 < k i) →
      ¬ B.FixedLoop hf h (word (axis (A.torus c)) k).toPath := by
  refine ⟨?_,DiscTest.of_torus_words hv Δ hs he A⟩
  intro test c k hk fix
  obtain ⟨y,hy,a,ht⟩ := A.genuine c
  obtain ⟨r,l,s,hl,hp,hpr,d,hd,hd0,hg,tr⟩ := disc_of_orders (hs.sncAt _) he a ht k hk
  exact test r l s hl hp hpr ((fixed_transport hv Δ tr).mpr fix) d hd hg (hd0.symm ▸ hy)

variable {act : G → E → E} (K : Deck f act) (eqv : Equivariant f act J.source L)
    (hf : IsCoveringMap f) (h : J.Laws f L) (B)
    (u : B.base ⁻¹' {x}) (z : f ⁻¹' {B.obj u.val})

/-- The unique deck transformation returning a transported frame to the chosen one.
No reference to a global system of paths or a finite quotient occurs here. -/
def returnLabel (γ : FundamentalGroup O.ratPt x) : G :=
  (K.fibre ((B.travel u u γ.toPath).follow hf h z).val z.val
    (((B.travel u u γ.toPath).follow hf h z).property.trans z.property.symm)).choose

variable {B}
include hv Δ in
theorem returnLabel_spec (γ : FundamentalGroup O.ratPt x) {w}
    (hw : B.Represents u u γ.toPath w) :
    act (returnLabel B K hf h u z γ) (w.follow hf h z).val = z.val := by
  have ew : w.follow hf h z = (B.travel u u γ.toPath).follow hf h z := by
    obtain ⟨a,ha⟩ := (Δ.over u).surjective z
    rw [← ha,hw.apply Δ hf h hv,(B.travel_spec u u γ.toPath).apply Δ hf h hv]
  rw [ew]
  exact (K.fibre _ z.val (((B.travel u u γ.toPath).follow hf h z).property.trans
    z.property.symm)).choose_spec

include hv Δ eqv in
theorem returnLabel_eq_one (γ : FundamentalGroup O.ratPt x) :
    returnLabel B K hf h u z γ = 1 ↔ B.FixedLoop hf h γ.toPath := by
  let w := B.travel u u γ.toPath
  have hw : B.Represents u u γ.toPath w := B.travel_spec ..
  have hs := returnLabel_spec hv Δ K hf h u z γ hw
  constructor
  · intro he
    rw [he,K.one] at hs
    apply (B.fixedLoop_iff hf h hv Δ _).mpr
    intro a
    obtain ⟨g,hg⟩ := K.fibre z.val (Δ.over u a).val (z.property.trans (Δ.over u a).property.symm)
    apply (Δ.over u).injective
    rw [← hw.apply Δ hf h hv]
    exact Subtype.ext ((w.follow_deck K eqv hf h z (Δ.over u a) g hg).symm.trans
      ((congrArg (act g) hs).trans hg))
  · intro fix
    apply K.free (w.follow hf h z).val
    exact hs.trans ((congrArg Subtype.val (fix u w hw z)).symm.trans (K.one _).symm)

/-- Actual monodromy at an arbitrary chart point and an arbitrary frame.
The return convention accounts for the reverse order of path multiplication. -/
def returnRep (hv : IsCoveringMap v) (Δ : B.Comparison f L v) (K : Deck f act)
    (eqv : Equivariant f act J.source L) (hf : IsCoveringMap f) (h : J.Laws f L)
    (u : B.base ⁻¹' {x}) (z : f ⁻¹' {B.obj u.val}) : FundamentalGroup O.ratPt x →* G where
  toFun := returnLabel B K hf h u z
  map_one' := by
    apply (returnLabel_eq_one hv Δ K eqv hf h u z 1).mpr
    apply (B.fixedLoop_iff hf h hv Δ _).mpr
    intro a
    exact congrFun hv.monodromy_refl a
  map_mul' γ δ := by
    let w := B.travel u u δ.toPath
    let w' := B.travel u u γ.toPath
    have hw : B.Represents u u δ.toPath w := B.travel_spec ..
    have hw' : B.Represents u u γ.toPath w' := B.travel_spec ..
    apply K.free ((w.comp w').follow hf h z).val
    refine (returnLabel_spec hv Δ K hf h u z (γ * δ) (hw.comp hw')).trans ?_
    change z.val = act (_ * _) (w'.follow hf h (w.follow hf h z)).val
    rw [K.mul,w'.follow_deck K eqv hf h _ z _ (returnLabel_spec hv Δ K hf h u z δ hw)]
    exact (returnLabel_spec hv Δ K hf h u z γ hw').symm

end Detection
section Linear
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℝ V]

/-- The meridians commute before applying any representation. -/
theorem axis_commute {X : Type} [TopologicalSpace X] (t : C(Fin n → Circle,X)) (i j : Fin n) :
    Commute (axis t i) (axis t j) :=
  ((Commute.all (axisLoop turn i) (axisLoop turn j)).map (loopClass _)).map
    (FundamentalGroup.map t 1)

/-- A single power can remove finite parts of local monodromy. -/
theorem word_powered (g : Fin n → G) (comm : ∀ i j, Commute (g i) (g j)) (k : Fin n → ℕ)
    (m : ℕ) : word (fun i => g i ^ m) k = word g k ^ m := by
  rw [word_pow g k m comm]
  unfold word
  congr 2
  funext i
  rw [← pow_mul,Nat.mul_comm]

/-- A finite sufficient condition on the actual return matrices at a torus.
The displacements need not be collinear and some axes may act trivially. -/
def PositiveShifts (g : Fin n → (V ≃ₗ[ℝ] V)) : Prop :=
  ∃ (m : ℕ) (v : V) (ℓ : V →ₗ[ℝ] ℝ), 0 < m ∧
    (∀ i j, (g i ^ m) ((g j ^ m) v - v) = (g j ^ m) v - v) ∧
    (∀ i, 0 ≤ ℓ ((g i ^ m) v - v)) ∧ ∃ i, 0 < ℓ ((g i ^ m) v - v)

theorem PositiveShifts.infinite_word {g : Fin n → (V ≃ₗ[ℝ] V)} (sh : PositiveShifts g)
    (comm : ∀ i j, Commute (g i) (g j)) (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    ¬ IsOfFinOrder (word g k) := by
  obtain ⟨m,v,ℓ,_,hf,hn,i,hi⟩ := sh
  let ρ : (V ≃ₗ[ℝ] V) →* Module.End ℝ V :=
    { toFun := fun a => a.toLinearMap, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have test : HasShear (fun i => g i ^ m) (fun _ _ => 0) :=
    ⟨V,inferInstance,inferInstance,ρ,v,ℓ,fun i _ j _ => hf i j,fun j _ => hn j,i,rfl,hi⟩
  intro h
  apply test.infinite_of_support k (fun i => iff_of_true (hk i) rfl)
  rw [word_powered g comm]
  exact h.pow

end Linear
end LogPullback
open LogPullback Resolved Q478.Twelve.PeriodFrames Q478.Hodge
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
attribute [local instance] discreteGL discreteGL_spec

namespace SelectedFrame
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀} {J : ComplexAtlas R}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} (F : SelectedFrame G H L f P)
    {n : ℕ} (t : C(Fin n → Circle,P.O.ratPt)) (u : F.B.base ⁻¹' {t 1})
    (z : F.C.Z.proj ⁻¹' {F.B.obj u.val})

/-- Meridians in the real commutant of the actual selected frame cover.
The same starting frame is used for all branches of a crossing. -/
def meridianReturns (i : Fin n) :=
  returnLabel F.B F.C.deck F.C.covering F.C.laws u z (axis t i)

/-- One can compute each matrix with any walk representing the axis. -/
theorem meridianReturns_eq_iff (i : Fin n) {w} (hw : F.B.Represents u u (axis t i).toPath w)
    (g : Commutant (J := J) G H F.A F.q F.i₀ ≃ₗ[ℝ] Commutant (J := J) G H F.A F.q F.i₀) :
    F.meridianReturns t u z i = g ↔
      retDeck F.C.Z g (w.follow F.C.covering F.C.laws z).val = z.val := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  have e := returnLabel_spec hv Δ F.C.deck F.C.covering F.C.laws u z (axis t i) hw
  exact ⟨fun h => h ▸ e,fun h => F.C.deck.free _ (e.trans h.symm)⟩

theorem meridianReturns_commute (i k : Fin n) :
    Commute (F.meridianReturns t u z i) (F.meridianReturns t u z k) := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  exact (axis_commute t i k).map (returnRep hv Δ F.C.deck F.C.equivariant F.C.covering F.C.laws u z)

theorem meridianReturns_word (k : Fin n → ℕ) :
    word (F.meridianReturns t u z) k = 1 ↔
      F.B.FixedLoop F.C.covering F.C.laws (word (axis t) k).toPath := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  let σ := returnRep hv Δ F.C.deck F.C.equivariant F.C.covering F.C.laws u z
  exact (congrArg (· = 1) (map_word σ (axis t) k)).symm.to_iff.trans
    (returnLabel_eq_one hv Δ F.C.deck F.C.equivariant F.C.covering F.C.laws u z _)

variable {T : SchFT ℂ} {j : P.O ⟶ T} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → T.X.IdealSheafData} {D : Set T.X}

/-- Exact obstruction on the selected, unreduced frame cover. A finite order
word would be killed by multiplying every contact order by its order. -/
theorem discTest_iff_infinite (hs : T.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (A : TorusFamily j I D) : DiscTest F.B F.C.covering F.C.laws j D ↔
      ∀ c (u : F.B.base ⁻¹' {A.torus c 1}) (z : F.C.Z.proj ⁻¹' {F.B.obj u.val})
        (k : Fin (A.k c) → ℕ), (∀ i, 0 < k i) →
        ¬ IsOfFinOrder (word (F.meridianReturns (A.torus c) u z) k) := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  rw [discTest_iff_torus_words hv Δ hs he A]
  constructor
  · intro test c u z k hk fin
    obtain ⟨m,hm,kill⟩ := fin.exists_pow_eq_one
    rw [word_pow _ _ _ (F.meridianReturns_commute _ u z)] at kill
    exact test c _ (fun i => Nat.mul_pos (hk i) hm) ((F.meridianReturns_word _ u z _).mp kill)
  · intro h c k hk fix
    obtain ⟨x,hx⟩ := F.B.onto (A.torus c 1)
    obtain ⟨b,hb⟩ := F.C.surj (F.B.obj x)
    let u : F.B.base ⁻¹' {A.torus c 1} := ⟨x,hx⟩
    let z : F.C.Z.proj ⁻¹' {F.B.obj u.val} := ⟨b,hb⟩
    apply h c u z k hk
    rw [(F.meridianReturns_word _ u z k).mpr fix]
    exact IsOfFinOrder.one

/-- Finitely many tests with independent base frames, one per torus. -/
def BoundaryShifts (A : TorusFamily j I D) : Prop :=
  ∀ c, ∃ (u : F.B.base ⁻¹' {A.torus c 1}) (z : F.C.Z.proj ⁻¹' {F.B.obj u.val}),
    PositiveShifts (F.meridianReturns (A.torus c) u z)

/-- No bound or extra test on the orders of contact is necessary. -/
theorem discTest_of_boundaryShifts (hs : T.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (A : TorusFamily j I D) (sh : F.BoundaryShifts A) :
    DiscTest F.B F.C.covering F.C.laws j D := by
  obtain ⟨Y,tY,v,hv,⟨Δ⟩⟩ := F.C.originalDescent F.B F.op F.respect
  apply DiscTest.of_torus_words hv Δ hs he A
  intro c k hk fix
  obtain ⟨u,z,h⟩ := sh c
  apply h.infinite_word (F.meridianReturns_commute _ u z) k hk
  rw [(F.meridianReturns_word _ u z k).mpr fix]
  exact IsOfFinOrder.one

/-- Direct entry point for the same selected frame used in the main induction. -/
theorem rankSections_of_boundaryShifts [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    (hd : DenseRange j.hom) (hs : T.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (hD : NC T.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) (A : TorusFamily j I D)
    (sh : F.BoundaryShifts A) (big : Big (logCanonical T.π D)) :
    RankSections F.B F.C.covering F.C.laws :=
  .of_big_log_model hd hD hoff (F.discTest_of_boundaryShifts hs he A sh) big

#print axioms LogPullback.disc_normal_word
#print axioms LogPullback.disc_of_orders
#print axioms LogPullback.TorusFamily.exists_of_snc
#print axioms LogPullback.discTest_iff_torus_words
#print axioms discTest_iff_infinite
#print axioms meridianReturns_eq_iff
#print axioms discTest_of_boundaryShifts
#print axioms rankSections_of_boundaryShifts
end SelectedFrame
end Positive.Active

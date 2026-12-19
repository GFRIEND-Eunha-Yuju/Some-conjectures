import HiggsLocalExtension
import ArcSheetTest

/-! # §4.3: filling exactly the omitted axes of the resolved sheet

A single normal circle at a crossing can be moved off the other components.
Compare it there with the actual transverse parameter on an arc witnessing
that prime. This comparison takes place upstairs, before projecting loops.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Filter Topology Metric Set Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Scheme.IdealSheafData
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection Resolved LogPullback

namespace PolyDisc
variable {X : Type} [TopologicalSpace X] {n : ℕ} {ρ s : ℝ}

/-- The unramified central slice of the given punctured normal chart. -/
def centralSlice {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n ρ))
    (hρ : 0 < ρ) : C((Fin n → punctured ρ), X) where
  toFun z := χ (0,fun i => (z i).val)
  continuous_toFun := hc.comp_continuous (f := fun z : Fin n → punctured ρ =>
    (0,fun i => (z i).val)) (by fun_prop) fun z => ⟨by simpa using hρ,fun i => (z i).property⟩

/-- The actual torus traced by the parameters of a punctured product. -/
def radiusTorus (d : C((Fin n → punctured ρ), X)) (hs : 0 < s) (hsρ : s < ρ) :
    C(Fin n → Circle,X) where
  toFun θ := d (fun i => ⟨(s : ℂ) * (θ i : ℂ),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (θ i).coe_ne_zero,
    by simpa [abs_of_pos hs] using hsρ⟩)
  continuous_toFun := by fun_prop

theorem radiusTorus_normal {A Z : SchFT ℂ} {w : A ⟶ Z} {ι : Type}
    {J : ι → Z.X.IdealSheafData} {y : Z.ratPt} {l : Fin n → ι}
    {χ : ℂ × (Fin n → ℂ) → A.ratPt} (hc : ContinuousOn χ (domain n ρ))
    (g : NormalGerm w J y l χ) (hs : 0 < s) (hsρ : s < ρ) :
    IsNormalTorus w J y l (radiusTorus (centralSlice hc (hs.trans hsρ)) hs hsρ) := by
  have hv : ((0,fun _ => (s : ℂ)) : ℂ × (Fin n → ℂ)) ∈ domain n ρ :=
    ⟨by simpa using hs.trans hsρ,fun _ => (Disc.point hs hsρ).property⟩
  exact ⟨χ,ρ,hc,_,hv,⟨g⟩,rfl⟩

/-- The loop comparison does not require fixing the two presentations of
its base point by a cast. -/
theorem axis_radiusTorus (d : C((Fin n → punctured ρ),X)) (hs : 0 < s) (hsρ : s < ρ)
    (k : Fin n) : LoopTransport (FundamentalGroup.map d _ (axisClass hs hsρ k))
      (LocalSystem.axis (radiusTorus d hs hsρ) k) := by
  apply LoopTransport.of_pointwise (p := (axis hs hsρ k).map d.continuous)
    (q := (loopPath (axisLoop turn k)).map (radiusTorus d hs hsρ).continuous)
  intro u
  apply congrArg d
  funext i
  apply Subtype.ext
  change ((if i = k then Disc.generator hs hsρ else Path.refl (Disc.point hs hsρ)) u).val =
    (s : ℂ) * (↑(if i = k then turn u else (1 : Circle)) : ℂ)
  by_cases h : i = k
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h,Circle.coe_one,mul_one]; rfl

end PolyDisc

namespace SheetTest
variable {A Z O Y : SchFT ℂ} {w : A ⟶ Z} {n m : ℕ}
    {J : Fin m → Z.X.IdealSheafData} {y : Z.ratPt}

/-- Move a single axis to the open stratum of its own component, even if
all the other branches meet the centre. The other coordinates are fixed at
small nonzero values, not set to zero. -/
theorem axis_to_open_prime (hs : Z.π.SNCAt y.val.support J)
    (a : Fin n ≃ Scheme.Hom.active y.val.support J)
    {T : C(Fin n → Circle,A.ratPt)}
    (hT : IsNormalTorus w J y (fun i => (a i).val) T) (k : Fin n) :
    ∃ (x : Z.ratPt) (U : C(Fin 1 → Circle,A.ratPt)),
      x.val.support ∈ (J (a k)).support ∧
      (∀ l, l ≠ (a k).val → x.val.support ∉ (J l).support) ∧
      IsNormalTorus w J x (fun _ => (a k).val) U ∧ LoopTransport (axis T k) (axis U 0) := by
  obtain ⟨χ,R,hc,v,hv,⟨g⟩,rfl⟩ := hT
  have hR := lt_of_le_of_lt (norm_nonneg _) hv.1
  have hreg : ∀ᶠ z in 𝓝 y.val.support, ∀ i, Z.X.RegAt z (g.w i) ∧
      (J (a i)).stalk z = Ideal.span {g.w i z} :=
    eventually_all.mpr fun i => (g.regular i).eventually.and
      ((hs.fgAt _).eventually_eq (fgAt_span_singleton (g.regular i)) (g.eqn i))
  have ht : Tendsto (fun p => (g.g p).val.support) (𝓝 0) (𝓝 y.val.support) := by
    have h : Tendsto g.g (𝓝 0) (𝓝 y) := by
      have he := g.cont.self_of_nhds.tendsto
      rw [g.zero] at he
      exact he
    exact ((Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto y).comp h
  obtain ⟨_,hnear⟩ := hs.exists_raw
  have good := (((ht.eventually hreg).and (ht.eventually hnear)).and g.cont).and
    (g.normal.and g.lift)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp good
  obtain ⟨t,ht₀,ht'⟩ := exists_between (lt_min hε hR)
  obtain ⟨htε,htR⟩ := lt_min_iff.mp ht'
  let u : (Fin 1 → ℂ) → Fin n → ℂ := fun p i => if i = k then p 0 else (t : ℂ)
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases hi : i = k
    · simp only [u,ite_eq_left hi]; exact continuous_apply _
    · simp only [u,ite_eq_right hi]; exact continuous_const
  have hu₀ : u 0 ∈ ball 0 ε := by
    rw [mem_ball_zero_iff,pi_norm_lt_iff hε]
    intro i
    by_cases hi : i = k
    · simpa [u,hi] using hε
    · simpa [u,hi,abs_of_pos ht₀] using htε
  have near := (hu.tendsto 0).eventually (isOpen_ball.eventually_mem hu₀)
  let x := g.g (u 0)
  obtain ⟨⟨⟨hr,ha⟩,_⟩,heq,_⟩ := hball _ hu₀
  have mem (i : Fin n) : x.val.support ∈ (J (a i)).support ↔ u 0 i = 0 := by
    unfold x
    rw [(J (a i)).mem_support_iff_stalk_ne_top,(hr i).2,Ne,Ideal.span_singleton_eq_top,
      ← (g.g (u 0)).val.eval_ne_zero_iff,not_ne_iff,heq]
  let f : ℂ × (Fin 1 → ℂ) → ℂ × (Fin n → ℂ) := fun q => (0,u q.2)
  have hf : ContinuousOn (χ ∘ f) (domain 1 R) := by
    apply hc.comp (show Continuous f from continuous_const.prodMk (hu.comp continuous_snd)).continuousOn
    intro q hq
    refine ⟨by simpa [f] using hR,fun i => ?_⟩
    by_cases hi : i = k
    · simpa only [f,u,ite_eq_left hi] using hq.2 0
    · simp only [f,u,ite_eq_right hi]; exact (Disc.point ht₀ htR).property
  let g₁ : NormalGerm w J x (fun _ : Fin 1 => (a k).val) (χ ∘ f) := {
    w := fun _ => g.w k
    regular := fun _ => (hr k).1
    eqn := fun _ => (hr k).2
    g := g.g ∘ u
    zero := rfl
    cont := near.mono fun p hp => (hball _ hp).1.2.comp hu.continuousAt
    normal := by
      filter_upwards [near] with p hp i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact ((hball _ hp).2.1 k).trans (ite_eq_left rfl)
    lift := by
      filter_upwards [near] with p hp hn
      apply (hball _ hp).2.2
      intro i
      by_cases hi : i = k
      · simpa only [u,ite_eq_left hi] using hn 0
      · simpa only [u,ite_eq_right hi] using Complex.ofReal_ne_zero.mpr ht₀.ne' }
  have hv' (b : ℕ) : ((0,fun _ => (t : ℂ)) : ℂ × (Fin b → ℂ)) ∈ domain b R :=
    ⟨by simpa using hR,fun _ => (Disc.point ht₀ htR).property⟩
  refine ⟨x,normalTorus hf (hv' 1),(mem k).mpr (ite_eq_left rfl),?_,
    ⟨_,R,hf,_,hv' 1,⟨g₁⟩,rfl⟩,?_⟩
  · intro l hl hx
    obtain ⟨i,hi⟩ := a.surjective ⟨l,ha.2.2 l hx⟩
    have hne : i ≠ k := by
      rintro rfl
      exact hl (congrArg Subtype.val hi).symm
    have hz := (mem i).mp (by rw [hi]; exact hx)
    exact (Complex.ofReal_ne_zero.mpr ht₀.ne') ((ite_eq_right hne).symm.trans hz)
  · have tr := LoopTransport.of_homotopy (normalTorus_homotopic hc hv (hv' n))
      (loopPath (axisLoop turn k))
    refine tr.trans (LoopTransport.of_pointwise (p := (loopPath (axisLoop turn k)).map
      (normalTorus hc (hv' n)).continuous) (q := (loopPath (axisLoop turn (0 : Fin 1))).map
      (normalTorus hf (hv' 1)).continuous) ?_)
    intro z
    apply congrArg χ
    refine Prod.ext rfl (funext fun i => ?_)
    change (t : ℂ) * (↑(if i = k then turn z else (1 : Circle)) : ℂ) =
      if i = k then (t : ℂ) * (↑(if (0 : Fin 1) = 0 then turn z else (1 : Circle)) : ℂ) else t
    by_cases hi : i = k <;> simp [hi]

variable {μ : Z ⟶ Y} {E : Set Y.X} {test : Arc μ E → Prop}

/-- On the one-component stratum, the actual lifted punctured arc is a
normal coordinate. Its transverse parameter is a generator of the prime,
not of a possibly ramified pullback from downstairs. -/
theorem single_lift_torus (P : Split μ E test) {i : Fin P.n} {b : Arc μ E}
    (hb : Single P.J i b) {L : ℂ → A.ratPt} {R s : ℝ} (hl : ContinuousOn L (punctured R))
    (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) (hs : 0 < s) (hsR : s < R) :
    ∃ (x : Z.ratPt) (U : C(Fin 1 → Circle,A.ratPt)),
      x.val = b.p 0 ∧ IsNormalTorus w P.J x (fun _ => i) U ∧
      LoopTransport (axis U 0) (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR))) := by
  classical
  let x : Z.ratPt := ⟨b.p 0,b.basePoint.self_of_nhds⟩
  have hi : (P.J i).stalk (b.p 0).support = Ideal.span {b.t (b.p 0).support} := by
    have hd : boundaryIdeal (μ.hom ⁻¹' E) = ∏ l, P.J l := boundaryIdeal_eq_prod P.hs P.support
    rw [← b.upstairs,hd,stalk_prod,Finset.prod_eq_single i]
    · intro l _ hl'
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hb.2 l hl' ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  let d (z : ℂ) : Z.ratPt := if h : Z.π.pt (b.p z) = Sp.pt (RingHom.id ℂ) then ⟨b.p z,h⟩ else x
  have eq : ∀ᶠ z in 𝓝 (0 : ℂ), (d z).val = b.p z := by
    filter_upwards [b.basePoint] with z hz
    simp [d,hz]
  have hd : HolAt d 0 := regAt_subtype.mpr (b.hol.congr (EventuallyEq.symm eq))
  let χ : ℂ × (Fin 1 → ℂ) → A.ratPt := fun q => L (q.2 0)
  have hc : ContinuousOn χ (domain 1 R) :=
    hl.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd).continuousOn (fun _ h => h.2 0)
  have h₀ : Tendsto (fun p : Fin 1 → ℂ => p 0) (𝓝 0) (𝓝 0) := (continuous_apply _).tendsto _
  let g : NormalGerm w P.J x (fun _ => i) χ := {
    w := fun _ => b.t
    regular := fun _ => b.regular
    eqn := fun _ => hi
    g := fun p => d (p 0)
    zero := Subtype.ext eq.self_of_nhds
    cont := by
      filter_upwards [h₀.eventually hd.eventually] with p h
      exact h.continuousAt.comp (f := fun p : Fin 1 → ℂ => p 0) (continuous_apply _).continuousAt
    normal := by
      filter_upwards [h₀.eventually eq,h₀.eventually b.param] with p he h j
      rw [Subsingleton.elim j (0 : Fin 1),he]; exact h
    lift := by
      filter_upwards [h₀.eventually eq,h₀.eventually (isOpen_ball.eventually_mem
        (mem_ball_self (x := (0 : ℂ)) (hs.trans hsR)))] with p he h hn
      exact Subtype.ext ((hp _ ⟨hn 0,mem_ball_zero_iff.mp h⟩).trans he.symm) }
  have hv : ((0,fun _ => (s : ℂ)) : ℂ × (Fin 1 → ℂ)) ∈ domain 1 R :=
    ⟨by simpa using hs.trans hsR,fun _ => (Disc.point hs hsR).property⟩
  refine ⟨x,normalTorus hc hv,rfl,⟨χ,R,hc,_,hv,⟨g⟩,rfl⟩,?_⟩
  apply LoopTransport.of_pointwise (p := (loopPath (axisLoop turn (0 : Fin 1))).map
    (normalTorus hc hv).continuous) (q := transverseCircle hl hs hsR)
  intro u
  change L ((s : ℂ) * (↑(if (0 : Fin 1) = 0 then turn u else (1 : Circle)) : ℂ)) =
    L ((s : ℂ) * (turn u : ℂ))
  rw [ite_eq_left rfl]

/-- Compare one coordinate of a crossing with an arbitrary transverse arc
on the same prime. This is an identity up to transport in the sheet itself. -/
theorem axis_to_single_lift [IsOpenImmersion w.hom] (P : Split μ E test)
    (he : μ.hom ⁻¹' E = (Set.range w.hom)ᶜ)
    (a : Fin n ≃ Scheme.Hom.active y.val.support P.J)
    {T : C(Fin n → Circle,A.ratPt)}
    (hT : IsNormalTorus w P.J y (fun i => (a i).val) T) (k : Fin n)
    {b : Arc μ E} (hb : Single P.J (a k).val b) {L : ℂ → A.ratPt} {R s : ℝ}
    (hl : ContinuousOn L (punctured R)) (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z)
    (hs : 0 < s) (hsR : s < R) :
    LoopTransport (axis T k) (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR))) := by
  have hsnc : Z.π.SNC P.J := μ.over ▸ P.hs
  have hsup (z : Z.X) : z ∈ (Set.range w.hom)ᶜ ↔ ∃ l, z ∈ (P.J l).support := by
    rw [← he]; exact P.support z
  obtain ⟨x,U,hx,hx',hU,hTU⟩ := axis_to_open_prime (hsnc.sncAt _) a hT k
  obtain ⟨z,V,hz,hV,hVL⟩ := single_lift_torus P hb hl hp hs hsR
  have hom := prime_tori_homotopic hsnc hsup (P.irred (a k)) (x := x) (y := z) hx
    (by rw [hz]; exact hb.1) hx' (by rw [hz]; exact hb.2) hU hV
  exact hTU.trans ((LoopTransport.of_homotopy hom (loopPath (axisLoop turn (0 : Fin 1)))).trans hVL)

end SheetTest

/-- Use the actual trace of the homotopy for the change of base point. -/
theorem LoopTransport.exists_rebase {X : Type} [TopologicalSpace X] {x y : X}
    {u : FundamentalGroup X x} {v : FundamentalGroup X y} (h : LoopTransport u v) :
    ∃ p : Path x y, u = (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm v := by
  obtain ⟨p,hp⟩ := h
  let q := Path.Homotopic.Quotient.mk p
  refine ⟨p,?_⟩
  change u.toPath = q.trans (v.toPath.trans q.symm)
  open Path.Homotopic.Quotient in
    rw [← trans_assoc,← hp,trans_assoc,trans_symm,trans_refl]

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames LocalFrames
attribute [local instance] discreteGL discreteGL_spec FinitePatch.irr FinitePatch.sm
  SelectedFrame.Restriction.top
namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (r : F.Restriction)
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} {ρ s : ℝ}
    (B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {y : B.Z.ratPt} (a : Fin n ≃ Scheme.Hom.active y.val.support B.boundary.J)

/-- No torsion hypothesis is needed to recognize *triviality*. Compare the
actual axis loop with a single transverse test on the resolved sheet. -/
theorem lifted_axis_eq_one_iff_omitted (hs : 0 < s) (hsρ : s < ρ)
    (d : C((Fin n → punctured ρ),B.C.ratPt))
    (hT : IsNormalTorus B.w B.boundary.J y (fun i => (a i).val) (PolyDisc.radiusTorus d hs hsρ))
    (p : Path r.o ((B.v ≫ π).pt (d (PolyDisc.base n hs hsρ)))) (k : Fin n) :
    r.liftedRep hs (B.v ≫ π) hsρ d p (PolyDisc.axisClass hs hsρ k) = 1 ↔
      (a k).val ∉ B.boundary.selected := by
  have := B.inc
  obtain ⟨b,hb⟩ := B.boundary.realized (a k).val
  have test : AtlasArc F.B F.C.covering F.C.laws j b ↔ ArcTrivial j r.monodromy b :=
    (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o b).trans
      (trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
        r.comparison r.chains r.x b).symm
  obtain ⟨D,l,hD,hl,hp⟩ := b.punctured_lift B.w (complement_of_square B.square)
  obtain ⟨t,ht,htD⟩ := exists_between hD
  have tr := (PolyDisc.axis_radiusTorus d hs hsρ k).trans
    (SheetTest.axis_to_single_lift B.boundary (complement_of_square B.square) a hT k hb hl hp ht htD)
  obtain ⟨q,hq⟩ := tr.exists_rebase
  let u : C(B.C.ratPt,P.O.ratPt) := ⟨(B.v ≫ π).pt,(B.v ≫ π).continuous_pt _⟩
  let τ := restrictRep r.monodromy u (a := d (PolyDisc.base n hs hsρ)) p
  have he (z : ℂ) (hz : z ∈ punctured D) : (j.pt (u (l z))).val = B.μ.hom.pt (b.p z) := by
    change (((B.v ≫ π) ≫ j).pt (l z)).val = _
    rw [show (B.v ≫ π) ≫ j = B.w ≫ B.μ from SFT.Hom.ext B.square.w]
    exact congrArg B.μ.hom.pt (hp z hz)
  change τ (FundamentalGroup.map d _ (PolyDisc.axisClass hs hsρ k)) = 1 ↔
    ¬ (a k).val ∈ B.boundary.selected
  rw [r.selected_iff_not_atlasArc B hb,not_not,test,hq,
    ← Disc.monodromy_eq_one_iff τ hl ht htD q]
  unfold τ
  rw [Disc.monodromy_restrict]
  exact (arcTrivial_iff_disc (u.continuous.comp_continuousOn hl) he ht htD
    (p.trans (q.map u.continuous))).symm

/-- On the same torsion-free sheet, the omitted prime labels are exactly
the finite axes of the actual lifted representation. -/
theorem lifted_axis_finite_iff_omitted (free : TorsionFreeOn r.monodromy (B.v ≫ π))
    (hs : 0 < s) (hsρ : s < ρ) (d : C((Fin n → punctured ρ),B.C.ratPt))
    (hT : IsNormalTorus B.w B.boundary.J y (fun i => (a i).val) (PolyDisc.radiusTorus d hs hsρ))
    (p : Path r.o ((B.v ≫ π).pt (d (PolyDisc.base n hs hsρ)))) (k : Fin n) :
    IsOfFinOrder (r.liftedRep hs (B.v ≫ π) hsρ d p (PolyDisc.axisClass hs hsρ k)) ↔
      (a k).val ∉ B.boundary.selected := by
  rw [← r.lifted_axis_eq_one_iff_omitted B a hs hsρ d hT p k]
  exact ⟨free _ p ((PolyDisc.axis hs hsρ k).map d.continuous), fun h => h.symm ▸ IsOfFinOrder.one⟩

/-- Simultaneous filling, also for proper subsets of the omitted axes. -/
theorem lifted_frame_extension_iff_omitted (free : TorsionFreeOn r.monodromy (B.v ≫ π))
    (hs : 0 < s) (hsρ : s < ρ) (d : C((Fin n → punctured ρ),B.C.ratPt))
    (hT : IsNormalTorus B.w B.boundary.J y (fun i => (a i).val) (PolyDisc.radiusTorus d hs hsρ))
    (S : Set (Fin n)) :
    ExtendsAlong r.v ((⟨(B.v ≫ π).pt,(B.v ≫ π).continuous_pt _⟩ :
      C(B.C.ratPt,P.O.ratPt)).comp d) (PolyDisc.inclusion S ρ) ↔
      S ⊆ {k | (a k).val ∉ B.boundary.selected} := by
  let p := r.route ((B.v ≫ π).pt (d (PolyDisc.base n hs hsρ)))
  rw [r.lifted_frame_extension hs hsρ (B.v ≫ π) free d p S,Set.subset_def]
  exact forall_congr' fun k => imp_congr_right fun _ =>
    r.lifted_axis_finite_iff_omitted B a free hs hsρ d hT p k

/-- For the original unramified slice, normality of the torus is proved
from the germ. The omitted components can all be filled at once. -/
theorem lifted_frame_extension_omitted (free : TorsionFreeOn r.monodromy (B.v ≫ π))
    {χ : ℂ × (Fin n → ℂ) → B.C.ratPt} (hc : ContinuousOn χ (domain n ρ)) (hρ : 0 < ρ)
    (g : NormalGerm B.w B.boundary.J y (fun i => (a i).val) χ) :
    ExtendsAlong r.v ((⟨(B.v ≫ π).pt,(B.v ≫ π).continuous_pt _⟩ :
      C(B.C.ratPt,P.O.ratPt)).comp (PolyDisc.centralSlice hc hρ))
      (PolyDisc.inclusion {k | (a k).val ∉ B.boundary.selected} ρ) := by
  obtain ⟨s,hs,hsρ⟩ := exists_between hρ
  exact (r.lifted_frame_extension_iff_omitted B a free hs hsρ _
    (PolyDisc.radiusTorus_normal hc g hs hsρ) _).mpr (Set.Subset.refl _)

end SelectedFrame.Restriction

#print axioms SheetTest.axis_to_open_prime
#print axioms SheetTest.axis_to_single_lift
#print axioms SelectedFrame.Restriction.lifted_axis_eq_one_iff_omitted
#print axioms SelectedFrame.Restriction.lifted_axis_finite_iff_omitted
#print axioms SelectedFrame.Restriction.lifted_frame_extension_iff_omitted
#print axioms SelectedFrame.Restriction.lifted_frame_extension_omitted

end Positive.Active

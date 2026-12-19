import HiggsPluckerFrame

/-! # Fewer global filtration blocks for the positivity test (§4.3)

The jump set is selected analytically, before the projective model or any
algebraic columns are given. Even when a jump occurs in several of the
immersive exchanges, its determinant line is used only once. There are no
bundles, generation hypotheses or kernel comparisons at the omitted jumps.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {B Q R : Flag M} {m : ℕ}

/-- The ratio of an exchange is determined by its one moving subspace.
The omitted factors of the analytic product cancel before any comparison. -/
theorem exchange_eq_of_fil_eq (b : Basis (Fin m) ℂ V) {a : System.Index B m}
    (s : Exchange a) (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    (hn : graphCoordinate b B Q a ≠ 0) (hn' : graphCoordinate b B R a ≠ 0)
    (he : Q.fil s.1.val = R.fil s.1.val) :
    graphCoordinate b B Q s.index / graphCoordinate b B Q a =
      graphCoordinate b B R s.index / graphCoordinate b B R a := by
  have hf : graphFrame B Q s.1.val = graphFrame B R s.1.val := by
    funext k
    unfold graphFrame
    apply Flag.injOn_P (Flag.hood_close hq s.1.val) (B.graph_mem _ _ _)
    · rw [he]
      exact B.graph_mem _ _ _
    · rw [Flag.P_graph hq, Flag.P_graph hr]
  unfold graphCoordinate
  rw [exchange_ratio (fun p j ↦ minor b (graphFrame B Q p.val) j) hn s,
    exchange_ratio (fun p j ↦ minor b (graphFrame B R p.val) j) hn' s, hf]

private theorem injOn_near {n : ℕ} {g : Cn n → Cn n} {z : Cn n}
    (ha : AnalyticAt ℂ g z) (hs : Function.Surjective (fderiv ℂ g z)) :
    ∃ U ∈ 𝓝 z, Set.InjOn g U := by
  let d := fderiv ℂ g z
  have hi : Function.Injective d.toLinearMap := LinearMap.injective_iff_surjective.mpr hs
  let e : Cn n ≃L[ℂ] Cn n := ContinuousLinearEquiv.ofBijective d
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hd : HasStrictFDerivAt g (e : Cn n →L[ℂ] Cn n) z := ha.hasStrictFDerivAt
  let h := hd.toOpenPartialHomeomorph g
  exact ⟨h.source, h.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, h.injOn⟩

end Higgs.Plucker

namespace SelectedFrame
open Higgs.Plucker
attribute [local instance] FinitePatch.et FinitePatch.inc FinitePatch.sm FinitePatch.irr
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
    {x : P.O.ratPt} {B : Flag M}

/-- At most `dim P.O.X` filtration subspaces separate points on a nonempty
open inside every neighbourhood. The *same* set of jumps works each time.
No assertion of unramifiedness at the prescribed centre is needed. -/
theorem exists_separating_jumps (D : PeriodData F.period x B) :
    ∃ I : Finset ↥(jumps B), I.card ≤ dim P.O.X ∧ (0 < dim P.O.X → I.Nonempty) ∧
      ∀ U ∈ 𝓝 x, ∃ W : Set P.O.ratPt, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
        Set.InjOn (fun y (p : ↥I) ↦ (D.flag y).fil p.val.val) W := by
  classical
  let b := finBasis ℂ V
  obtain ⟨a,ha⟩ := D.exists_ne b D.mem
  have hd : P.O.π.rdim x.val.support = dim P.O.X := by
    unfold dim
    rw [← P.O.π.rdim_eq_dim x.val.support]
    simp
  have hc := P.O.π.hasDim_an (y := Sp.pt (.id ℂ)) x
  rw [hd] at hc
  obtain ⟨e,he⟩ := hc
  obtain ⟨s,hs⟩ := F.exists_fixed_exchange D b ha e he
  let I := Finset.univ.image (fun i ↦ (s i).1)
  have hI (i) : (s i).1 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨I, Finset.card_image_le.trans (by simp), fun hn ↦ ⟨_, hI ⟨0,hn⟩⟩, ?_⟩
  intro U hU
  rw [← e.map_nhds_eq he, frequently_map] at hs
  obtain ⟨y,⟨_,hw,hn,hg⟩,hy,hu⟩ := (hs.and_eventually
    ((e.open_source.eventually_mem he).and (eventually_eventually_nhds.mpr hU))).exists
  rw [e.left_inv hy] at hw hn
  obtain ⟨N,hN,hgN⟩ := injOn_near hg.1 hg.2
  have hm : ∀ᶠ w in 𝓝 y, w ∈ U ∧ w ∈ e.source ∧ e w ∈ N ∧ w ∈ D.W ∧
      D.coordinate b w a ≠ 0 :=
    hu.and ((e.open_source.eventually_mem hy).and
      (((e.regAt hy).continuousAt.eventually hN).and ((D.opened.eventually_mem hw).and
        ((D.hol_coordinate b hw a).continuousAt.eventually_ne hn))))
  obtain ⟨W,hW,ho,hyW⟩ := mem_nhds_iff.mp hm
  refine ⟨W,ho,⟨y,hyW⟩,fun _ h ↦ (hW h).1,?_⟩
  intro v hv w hw heq
  obtain ⟨_,hv',hvN,hvD,hva⟩ := hW hv
  obtain ⟨_,hw',hwN,hwD,hwa⟩ := hW hw
  apply e.injOn hv' hw'
  apply hgN hvN hwN
  funext i
  dsimp only
  rw [e.left_inv hv', e.left_inv hw']
  exact exchange_eq_of_fil_eq b (s i) (D.hood _ hvD) (D.hood _ hwD) hva hwa
    (congrFun heq ⟨_, hI i⟩)

/-- Intersect the generation loci, not the test sets. In particular the
comparison sets at different jumps need never meet. -/
private theorem simultaneous {Y ι : Type} [TopologicalSpace Y] [Fintype ι]
    {W : Set Y} (ho : IsOpen W) (hn : W.Nonempty) (g : ι → Y → Prop)
    (hopen : ∀ i y, g i y → ∀ᶠ z in 𝓝 y, g i z)
    (hd : ∀ y ∈ W, ∀ i, ∃ᶠ z in 𝓝 y, g i z) : ∃ y ∈ W, ∀ i, g i y := by
  classical
  suffices ∀ s : Finset ι, ∃ y ∈ W, ∀ i ∈ s, g i y by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hn.choose_spec, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨y,hy,hs⟩ := ih
    have ht := (eventually_all_finset s).mpr (fun i hi ↦ hopen i y (hs i hi))
    obtain ⟨z,hp,hz,hs'⟩ := ((hd y hy p).and_eventually ((ho.eventually_mem hy).and ht)).exists
    exact ⟨z,hz,by simpa only [Finset.forall_mem_insert] using And.intro hp hs'⟩

/-- On a separating open, use only the determinant sections of the listed
blocks. The ambient coordinate basis may be chosen separately per block. -/
private theorem big_of_separating_open (D : PeriodData F.period x B)
    {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
    (j : P.O ⟶ T) [IsOpenImmersion j.hom] {m : ℕ} {I : Finset ↥(jumps B)}
    (A : ∀ p : ↥I, Block T.X (stepRank B p.val.val) m)
    (b : ↥I → Basis (Fin m) ℂ V) {W : Set P.O.ratPt}
    (ho : IsOpen W) (hn : W.Nonempty) (hw : W ⊆ D.W)
    (hi : Set.InjOn (fun y (p : ↥I) ↦ (D.flag y).fil p.val.val) W)
    (hr : ∀ y ∈ W, ∀ p, ∃ᶠ z in 𝓝 y,
      ((A p).specialize (b p) (j.pt z).val).ker ≤ ((D.flag z).fil p.val.val).dualAnnihilator) :
    Big (∏ p, (A p).line) := by
  classical
  let t := fun y : P.O.ratPt ↦ (j.pt y).val
  have ht : Continuous t := continuous_subtype_val.comp (j.continuous_pt _)
  have hh (y) (hy : y ∈ W) : ∀ᶠ z in 𝓝 y, D.flag z ∈ B.hood :=
    (ho.eventually_mem hy).mono fun z hz ↦ D.hood z (hw hz)
  have hg (y) (hy : y ∈ W) (p : ↥I) : ∃ᶠ z in 𝓝 y,
      (A p).Generates (t z).support ∧ (A p).LiesIn (b p) (t z) ((D.flag z).fil p.val.val) :=
    ((hr y hy p).and_eventually (hh y hy)).mono fun z hz ↦
      ((A p).ker_le_iff (b p) (t z) (stepRank_eq hz.2 p.val.val)).mp hz.1
  let g := fun (p : ↥I) y ↦ (A p).Generates (t y).support
  have hgo (p y) (hy : g p y) : ∀ᶠ z in 𝓝 y, g p z := by
    obtain ⟨a,ha⟩ := (A p).exists_ne (x := t y) hy
    filter_upwards [Higgs.eventually_eval_ne ((A p).reg a) ht.continuousAt ha] with z hz
    exact ((A p).generates_iff_exists_ne (t z)).mpr ⟨a,hz⟩
  obtain ⟨y,hy,gy⟩ := simultaneous ho hn g hgo fun w hw' p ↦
    (hg w hw' p).mono fun _ h ↦ h.1
  let idx := fun (p : ↥I) ↦ Fin (stepRank B p.val.val) → Fin m
  let r := fun a : (∀ p, idx p) ↦ ∏ p, (A p).detSection (a p)
  have hreg (a) : (∏ p, (A p).line).Reg (r a) :=
    LineBundle.reg_prod (N := fun p ↦ (A p).line) (f := fun p ↦ (A p).detSection (a p))
      fun p _ ↦ (A p).reg _
  choose a ha using fun p ↦ (A p).exists_ne (x := t y) (gy p)
  have hne : (t y).eval (r a) ≠ 0 := by
    simp only [r, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ ha p
  have lies (z) (hz : z ∈ W) (p : ↥I) {k : idx p} (hk : (t z).eval ((A p).detSection k) ≠ 0) :
      (A p).LiesIn (b p) (t z) ((D.flag z).fil p.val.val) :=
    (A p).liesIn_of_frequently (Finset.mem_filter.mp p.val.property).1 (b p) ht.continuousAt
      (D.hol z (hw hz)).continuousAt (hh z hz) hk ((hg z hz p).mono fun _ h ↦ h.2)
  apply F.big_of_period_test (j := j) (t := r) (i := a) hreg ho hy hne
  intro C hC _ hnz hprop
  apply Set.Subsingleton.countable
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw',rfl⟩
  apply congrArg F.period
  apply hi (hC hv) (hC hw')
  funext p
  obtain ⟨k,hk⟩ := hnz v hv
  obtain ⟨c,hc,he⟩ := hprop v hv w hw'
  simp only [r, map_prod] at hk he
  obtain ⟨hnk,d,hd,hd'⟩ := projective_factor (κ := idx)
    (fun p l ↦ (t v).eval ((A p).detSection l))
    (fun p l ↦ (t w).eval ((A p).detSection l)) k hk hc he p
  have hnk' := (mul_ne_zero_iff.mp (show d * (t w).eval ((A p).detSection (k p)) ≠ 0 by
    rw [← hd']; exact hnk)).2
  exact (A p).eq_of_projective (lies v (hC hv) p hnk) (lies w (hC hw') p hnk')
    (rank_hood (D.hood v (hw (hC hv))) _).le (rank_hood (D.hood w (hw (hC hw'))) _).le hnk hd hd'

/-- The global blocks are requested only *after* selecting the jumps. The
partial product, with no extra factors even at repeated exchanges, is big.
As in the full-system criterion, comparison is on the specified étale sheet
and may hold on a different locally dense set for each retained jump. -/
theorem exists_big_subproduct_of_dense_ker {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) :
    let B := F.q i (F.B.obj u)
    ∃ I : Finset ↥(jumps B), I.card ≤ dim P.O.X ∧ (0 < dim P.O.X → I.Nonempty) ∧
      ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
        (j : P.O ⟶ T) [IsOpenImmersion j.hom] {m : ℕ}
        (A : ∀ p : ↥I, Block T.X (stepRank B p.val.val) m) (b : ↥I → Basis (Fin m) ℂ V),
        (∀ p, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
          ((A p).specialize (b p) (j.pt (F.B.base w)).val).ker ≤
            ((F.q i (F.B.obj w)).fil p.val.val).dualAnnihilator}) →
        Big (∏ p, (A p).line) := by
  obtain ⟨D,he⟩ := F.exists_periodData_through hi
  obtain ⟨I,hc,hn,hsep⟩ := F.exists_separating_jumps D
  refine ⟨I,hc,hn,?_⟩
  intro T _ _ _ j _ m A b hr
  have hd : ∀ᶠ y in 𝓝 (F.B.base u), ∀ p, ∃ᶠ z in 𝓝 y,
      ((A p).specialize (b p) (j.pt z).val).ker ≤ ((D.flag z).fil p.val.val).dualAnnihilator := by
    apply eventually_all.mpr
    intro p
    rw [← F.B.etale.map_nhds_eq u, eventually_map]
    filter_upwards [he.eventually_nhds,hr p] with v hv hrv
    rw [← F.B.etale.map_nhds_eq v, frequently_map]
    refine ((mem_closure_iff_frequently.mp hrv).and_eventually hv).mono ?_
    rintro w ⟨hw,hw'⟩
    rw [hw']
    exact hw
  obtain ⟨W,ho,hw,hs,hinj⟩ := hsep _ ((D.opened.eventually_mem D.mem).and hd)
  exact F.big_of_separating_open D j A b ho hw (fun _ h ↦ (hs h).1) hinj fun _ h ↦ (hs h).2

/-- If a full algebraic system is already available, recover bigness of
its original line. At each discarded jump a single generating fibre anywhere
on the model suffices. There is no comparison with the flag there. -/
theorem exists_sparse_plucker_test {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) :
    let B := F.q i (F.B.obj u)
    ∃ I : Finset ↥(jumps B), I.card ≤ dim P.O.X ∧
      ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
        (j : P.O ⟶ T) [IsOpenImmersion j.hom] {m : ℕ}
        (A : System T.X B m) (b : Basis (Fin m) ℂ V),
        (∀ p ∈ I, ∀ᶠ v in 𝓝 u, v ∈ closure {w |
          ((A.block p).specialize b (j.pt (F.B.base w)).val).ker ≤
            ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator}) →
        (∀ p ∉ I, ∃ y : T.X.pt ℂ, (A.block p).Generates y.support) → Big A.line := by
  classical
  obtain ⟨I,hc,_,hbig⟩ := F.exists_big_subproduct_of_dense_ker hi
  refine ⟨I,hc,?_⟩
  intro T _ _ _ j _ m A b hr hg
  have hb := hbig j (fun p ↦ A.block p.val) (fun _ ↦ b) (fun p ↦ hr p.val p.property)
  have he : Eff (∏ p ∈ Iᶜ, (A.block p).line) := by
    apply Finset.prod_induction _ Eff (fun _ _ ↦ Eff.mul) eff_one
    intro p hp
    obtain ⟨y,hy⟩ := hg p (Finset.mem_compl.mp hp)
    obtain ⟨k,hk⟩ := (A.block p).exists_ne (x := y) hy
    refine ⟨_, (A.block p).reg k, y.support, ?_⟩
    rwa [← isUnit_map_iff y.evalOs, ← y.eval_def, isUnit_iff_ne_zero]
  rw [System.line, ← Finset.prod_mul_prod_compl I, ← Finset.prod_coe_sort]
  exact hb.mul_eff he

/-- In dimension one the selected set is a singleton, even for a flag with
arbitrarily many jumps. No global data for the other jumps occur. -/
theorem exists_big_block_of_curve {i : J.obj.ratPt} {u : P.T.ratPt}
    (hi : F.B.obj u ∈ F.A i) (hd : dim P.O.X = 1) :
    let B := F.q i (F.B.obj u)
    ∃ p : ↥(jumps B), ∀ {T : SchFT ℂ} [Smooth T.π] [IsIntegral T.X] [IsProjective T.π]
      (j : P.O ⟶ T) [IsOpenImmersion j.hom] {m : ℕ}
      (A : Block T.X (stepRank B p.val) m) (b : Basis (Fin m) ℂ V),
      (∀ᶠ v in 𝓝 u, v ∈ closure {w | (A.specialize b (j.pt (F.B.base w)).val).ker ≤
        ((F.q i (F.B.obj w)).fil p.val).dualAnnihilator}) → Big A.line := by
  let B := F.q i (F.B.obj u)
  obtain ⟨I,hc,hn,hbig⟩ := F.exists_big_subproduct_of_dense_ker hi
  have he : I.card = 1 := le_antisymm (hc.trans_eq hd)
    (Finset.card_pos.mpr (hn (by omega)))
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp he
  refine ⟨p,?_⟩
  intro T _ _ _ j _ m A b hr
  have h (q : ↥({p} : Finset ↥(jumps B))) :
      ∃ C : Block T.X (stepRank B q.val.val) m, C.line = A.line ∧
        ∀ᶠ v in 𝓝 u, v ∈ closure {w | (C.specialize b (j.pt (F.B.base w)).val).ker ≤
          ((F.q i (F.B.obj w)).fil q.val.val).dualAnnihilator} := by
    rw [Finset.mem_singleton.mp q.property]
    exact ⟨A,rfl,hr⟩
  choose C heq hC using h
  have hb := hbig j C (fun _ ↦ b) hC
  simpa only [heq, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_singleton, pow_one] using hb

#print axioms exchange_eq_of_fil_eq
#print axioms exists_separating_jumps
#print axioms exists_big_subproduct_of_dense_ker
#print axioms exists_sparse_plucker_test
#print axioms exists_big_block_of_curve
end SelectedFrame
end Positive.Active
end

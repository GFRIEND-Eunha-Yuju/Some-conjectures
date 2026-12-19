import DengBaseLine

/-! # One frame neighbourhood for all marked Griffiths powers

Choose the logarithmic chart before rounding any orders. An adapted punctured
frame on that chart can be added to the cover of *any* given prolongation:
the extended transition functions identify the two lines on the original cover.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open Deng Deng.MetricCocycle

namespace SelectedFrame.GriffithsPatch
section Charts
universe u
variable {Y : SchFT ℂ} {D : Set Y.X}

/-- Adjoin the adapted frame as chart `none`. The old charts `some i` still cover,
so matching on them transports the new frame to the prescribed line on all of `U`. -/
private theorem frame_of_adapted (hD : SNC Y.π D) {L : HolLine (Off D)}
    {w : Off D → ℝ} (hw : ∀ p, 0 < w p) {M : Y.X.Line} (hM : Prolongs D L w M)
    {U : Set Y.ratPt} (hU : IsOpen U) {u : (HolSheaf (Off D)).Rawˣ}
    (hu : ∀ p : Off D, p.val ∈ U → L.RegAt p u) (had : Adapted D U (length w u)) :
    ∃ f, ∀ y ∈ U, (frames (Y.holLine cxPt M)).frame f y := by
  obtain ⟨g,hg⟩ := hM
  have hne := hg.ne
  choose V a v ho hx ha hv ha' using hg
  let O (i : Option Y.ratPt) := i.elim U V
  let b (i : Option Y.ratPt) := i.elim u v
  have hopen (i) : IsOpen (O i) := by
    cases i with
    | none => exact hU
    | some j => exact ho j
  have hr (i) (p : Off D) (hp : p.val ∈ O i) : L.RegAt p (b i) := by
    cases i with
    | none => exact hu p hp
    | some j => exact (hv j p hp).1
  have had' (i) : Adapted D (O i) (length w (b i)) := by
    cases i with
    | none => exact had
    | some j => exact ha' j
  let d (i j : Option Y.ratPt) := vals (b i).val / vals (b j).val
  obtain ⟨C,hC,hf⟩ := ExtendCocycle.lift hD O hopen (fun y ↦ ⟨some y,hx y⟩) d
    (fun i j p hi hj ↦ holAt_ratio (hr i p hi) (hr j p hj))
    (fun i j p _ _ ↦ by
      simp only [d,Pi.div_apply,div_mul_div_cancel₀ (vals_ne (b j) p),div_self (vals_ne (b i) p)])
    (fun i j k p _ _ _ ↦ div_mul_div_cancel₀ (vals_ne (b j) p))
    (fun i j ↦ belowPole_ratio hD.isClosed L hw (hr i) (hr j) (had' i) (had' j))
  have mem (i y) (hy : y ∈ V i) : y ∈ C.domain (some i) := by rw [hC]; exact hy
  -- Only ratios in the same line are continuous. The common marking cancels off D.
  have eq (i j) : Set.EqOn (C.factor (some i) (some j))
      (vals (a i).val / vals (a j).val) (V i ∩ V j) := by
    apply ExtendCocycle.equality hD ((ho i).inter (ho j))
    · exact fun y hy ↦ (C.hol _ _ y (mem i y hy.1) (mem j y hy.2)).continuousAt
    · exact fun y hy ↦ (holAt_ratio (ha i y hy.1) (ha j y hy.2)).continuousAt
    · intro p hp
      rw [hf (some i) (some j) p hp.1 hp.2]
      change vals (v i).val p / vals (v j).val p = vals (a i).val p.val / vals (a j).val p.val
      rw [(hv i p hp.1).2,(hv j p hp.2).2,mul_div_mul_left _ _ (hne p)]
  obtain ⟨t,ht,-⟩ := match_frames C.line (Y.holLine cxPt M) V ho (fun y ↦ ⟨y,hx y⟩)
    (fun i ↦ C.frame (some i)) a (fun i y hy ↦ C.regular (mem i y hy)) ha (by
      intro i j y hi hj
      rw [C.transition (mem i y hi) (mem j y hj),mul_div_cancel_right₀ _ (vals_ne _ _)]
      exact eq i j (show y ∈ V i ∩ V j from ⟨hi,hj⟩))
  refine ⟨vals (t * C.frame none).val,fun y hy ↦ ⟨t * C.frame none,?_,rfl⟩⟩
  rw [← ht,Units.val_mul]
  exact LineBundle.regAt_principal_mul.mpr (C.regular (by rw [hC]; exact hy))

open Deng.RoundGauge

/-- The open set depends on the original log bounds, not on the integer corrections. -/
private theorem common_power_chart {I : Type u} (C : HolCocycle (Off D) I)
    (hD : IsClosed D) {m : I → Off D → ℝ} (hg : C.HasLogGauge m)
    {w : Off D → ℝ} (hw : ∀ p, 0 < w p)
    (hm : ∀ i p, p ∈ C.domain i → m i p = (length w (C.frame i) p) ^ 2) (x : Y.ratPt) :
    ∃ U : Set Y.ratPt, IsOpen U ∧ x ∈ U ∧ ∀ n : ℕ, ∃ v : (HolSheaf (Off D)).Rawˣ,
      (∀ p : Off D, p.val ∈ U → (C.line ^ n).RegAt p v) ∧ Adapted D U (length (w ^ n) v) := by
  by_cases hx : x.val.support ∈ D
  · obtain ⟨a,r,φ,c,l,b,k,t,A,B,hφ,he,hA,hB,h⟩ := hg x hx
    have h' := ((punct_val D x).eventually (a.pos hD)).and h
    rw [punct,Deng.away,eventually_comap,eventually_nhdsWithin_iff] at h'
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem (a.logLocus_mem hφ) h')
    have hp (p : Off D) (hv : p.val ∈ U) := (hU hv).2 p.property p rfl
    have hne (p : Off D) (hv : p.val ∈ U) (i : Fin r) : φ p.val i ≠ 0 := by
      have hpos := (hp p hv).1
      change 0 < a.radius p.val at hpos
      rw [a.radius_eq_prod_norm he] at hpos
      exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hpos.ne' i (Finset.mem_univ i))
    have hl (p : Off D) (hq : p.val ∈ U) : 0 ≤ l p := by
      rw [((hp p hq).2.1 _ (C.mem_anchor p)).2.2]
      exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine ⟨U,ho,hu,fun n ↦ ?_⟩
    let g (p : Off D) := adjust (order b n) (φ p.val)
    let f (i : I) (p : Off D) := g p * c i p ^ n
    have hf (i) (p : Off D) (hv : p.val ∈ U) (hi : p ∈ C.domain i) :
        HolAt (f i) p ∧ f i p ≠ 0 := by
      obtain ⟨hc,hn,-⟩ := (hp p hv).2.1 i hi
      have hgp : HolAt g p := (hol_adjust (hU hv).1.1 (hne p hv) (order b n)).comp regAt_subtype_val
      exact ⟨hgp.mul (hc.pow _),mul_ne_zero (adjust_ne (hne p hv) _) (pow_ne_zero _ hn)⟩
    obtain ⟨v,hr,hv⟩ := C.power_frame n (ho.preimage continuous_subtype_val) f hf (by
      intro i j p hv hi hj
      dsimp only [f]
      rw [mul_assoc,← mul_pow,(hp p hv).2.2.1 i j hi hj])
    have had := adapted_of_bounds hD a ho he (fun _ hv ↦ (hU hv).1) l b k t hA hB hl
      (fun p hq ↦ (hp p hq).2.2.2.1) (fun p hq ↦ (hp p hq).2.2.2.2) n
    refine ⟨v,hr,fun z hz hd e ↦ ?_⟩
    have eq : length (w ^ n) v =ᶠ[punct D z] fun p ↦ ‖g p‖ * l p ^ n := by
      filter_upwards [punct_mem D (ho.mem_nhds hz)] with p hq
      have hi := C.mem_anchor p
      have hn : 0 ≤ length w (C.frame (C.anchor p)) p := mul_nonneg (norm_nonneg _) (hw p).le
      rw [length,hv _ p hq hi,((hp p hq).2.1 _ hi).2.2,hm _ p hi,Real.sqrt_sq hn]
      dsimp only [f,length,Pi.pow_apply]
      rw [norm_mul,norm_mul,norm_pow,norm_pow,mul_pow,mul_pow,mul_assoc,mul_assoc]
    obtain ⟨hs,α,B',hα,hB',hb⟩ := had z hz hd e
    refine ⟨(Slow.off_germ_iff e eq).mpr hs,α,B',hα,hB',?_⟩
    filter_upwards [eq,hb] with p heq hb' using heq.symm ▸ hb'
  · let p : Off D := ⟨x,hx⟩
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp (C.opened (C.anchor p))
    have hs : Continuous (fun z : Y.ratPt ↦ z.val.support) :=
      Scheme.pt.continuous_support.comp continuous_subtype_val
    refine ⟨V ∩ {z | z.val.support ∉ D},hV.inter (hD.isOpen_compl.preimage hs),⟨?_,hx⟩,
      fun n ↦ ⟨C.frame (C.anchor p) ^ n,?_,fun _ hz hd ↦ (hz.2 hd).elim⟩⟩
    · change p ∈ Subtype.val ⁻¹' V
      rw [he]; exact C.mem_anchor p
    · intro q hq
      have hi : q ∈ C.domain (C.anchor p) := by rw [← he]; exact hq.1
      rw [Units.val_pow_eq_pow_val]
      exact (C.regular hi).pow n
end Charts

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open PathGeneration
open scoped TensorProduct
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)

/-- A common neighbourhood trivializes every marked power, with arbitrary real log weights. -/
theorem BaseEstimate.uniform_frames (hg : BaseEstimate h W) {N : ℕ → W.T.X.Line}
    (hn : ∀ n, BasePower h W n (N n)) (x : W.T.ratPt) :
    ∃ U ∈ 𝓝 x, ∀ n : ℕ, ∃ f, ∀ y ∈ U, (frames (W.T.holLine cxPt (N n))).frame f y := by
  obtain ⟨U,ho,hx,hU⟩ := common_power_chart (baseCocycle h W) W.snc.isClosed hg
    (baseWeight_pos h W) (baseWeight_sq h W) x
  refine ⟨U,ho.mem_nhds hx,fun n ↦ ?_⟩
  obtain ⟨v,hv,had⟩ := hU n
  exact frame_of_adapted W.snc (w := baseWeight h W ^ n)
    (fun p ↦ pow_pos (baseWeight_pos h W p) n) (hn n) ho hv had

#print axioms BaseEstimate.uniform_frames
end SelectedFrame.GriffithsPatch
end Positive.Active
end

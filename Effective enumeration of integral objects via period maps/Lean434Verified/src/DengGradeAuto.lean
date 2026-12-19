import DengRankClumping
import DengVBStrata
import DengGradeBottom

/-! # Finding a strict window in the actual rank profile

`WeightTop` can hold in the middle of a plateau. We search the finite effective
range at one centre instead. The cut so obtained kills all higher *subsheaves*,
not just the fibres of a truncated flag. Simplicity is needed only in a nonempty
upper tail to obtain the terminal line. When every jump is simple the same test
also supplies the ambient generation of the analytic flag.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
open scoped TensorProduct
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency true

namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame Deng.BlockRead
open Higgs.Plucker Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC PolyDisc PureFrameTate

namespace GradeAuto
variable (B : ℤ) (ρ : ℤ → ℕ)

/-- Maximum occupied position in the effective range, with default zero for an
empty flag. No witness or choice of the desired line enters this definition. -/
def last : ℤ :=
  let s := (Finset.Icc 0 B).filter fun i ↦ 0 < ρ i
  (insert 0 s).max' (Finset.insert_nonempty _ _)

private theorem last_mem : last B ρ = 0 ∨ (0 ≤ last B ρ ∧ last B ρ ≤ B) ∧ 0 < ρ (last B ρ) := by
  let s := (Finset.Icc 0 B).filter fun i ↦ 0 < ρ i
  have hm : last B ρ ∈ insert 0 s := Finset.max'_mem _ _
  simpa only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] using hm

theorem bounds (hB : 0 ≤ B) : 0 ≤ last B ρ ∧ last B ρ ≤ B := by
  rcases last_mem B ρ with hz | h
  · rw [hz]; exact ⟨le_rfl,hB⟩
  · exact h.1

theorem le_last (hB : 0 ≤ B) (hu : ∀ i, B < i → ρ i = 0) {a : ℤ} (ha : 0 < ρ a) :
    a ≤ last B ρ := by
  rcases le_total a 0 with h | h
  · exact h.trans (bounds B ρ hB).1
  have h' : a ≤ B := le_of_not_gt fun he ↦ (hu a he).not_gt ha
  let s := (Finset.Icc 0 B).filter fun i ↦ 0 < ρ i
  have hm : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h,h'⟩,ha⟩
  exact Finset.le_max' (insert 0 s) a (Finset.mem_insert_of_mem hm)

theorem above (hB : 0 ≤ B) (hu : ∀ i, B < i → ρ i = 0) {q : ℤ} (hq : last B ρ < q) :
    ρ q = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ hq.not_ge (le_last B ρ hB hu h)

theorem last_pos (h0 : 0 < ρ 0) : 0 < ρ (last B ρ) := by
  rcases last_mem B ρ with hz | h
  · rwa [hz]
  · exact h.2

/-- A zero-rank locally free interval means equality inside the original module,
not merely an abstract isomorphism of its two steps. -/
theorem equal_of_free_zero {Y : SchFT ℂ} {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {P Q : M.Sub} (i : P ≤ Q) (hf : ∀ y, (subquotient i).FreeAt y (Fin 0)) : Q = P := by
  refine le_antisymm (ModSh.Sub.le_def.mpr fun y v hv ↦ ?_) i
  obtain ⟨c⟩ := (hf y).exists_basis
  have he := (project_eq_iff i (x := y) ⟨v,hv⟩ 0).mp
    (c.repr.injective (Finsupp.ext fun j ↦ Fin.elim0 j))
  change v - 0 ∈ P y at he
  rwa [sub_zero] at he
end GradeAuto

attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "Z₁" => X.T.B.Z
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "𝒫" => X.r.generalFlag h X.T.B
local notation "k₀" => finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)
local notation "B₀" => 2 * width I
local notation "d₀" => ((l+1 : ℕ) : ℤ)
variable (x₁ : X.T.B.Z.ratPt)

/-- Even a crossing stalk has the rank read at an arbitrary other centre. -/
theorem profile_stalk_rank (p : ℤ) (y : (Z₁).ratPt) :
    finrank ((HolSheaf (Z₁).ratPt) y) (((𝒫) p).mod y) = (𝒞 x₁).m.rankAtCenter p := by
  have := ret_ratPt_connected (Z₁)
  have hf := X.r.generalFlag_freeAt_arbitrary h X.T.B p
  obtain ⟨c⟩ := (hf y).exists_basis
  exact (finrank_eq_card_basis c).trans ((Fintype.card_fin _).trans
    ((rank_locally_constant hf).apply_eq_of_preconnectedSpace y x₁))

private theorem profile_eq (y : (Z₁).ratPt) (p : ℤ) : (𝒞 y).m.rankAtCenter p = (𝒞 x₁).m.rankAtCenter p :=
  (X.profile_stalk_rank h y p y).symm.trans (X.profile_stalk_rank h x₁ p y)

/-- Equality at one centre detects equality of the prolonged subobjects,
including all boundary stalks and arbitrarily long plateaux. -/
theorem profile_flag_eq_iff (p q : ℤ) : (𝒫) p = (𝒫) q ↔ (𝒞 x₁).m.rankAtCenter p = (𝒞 x₁).m.rankAtCenter q := by
  constructor
  · intro he
    rw [← X.profile_stalk_rank h x₁ p x₁, ← X.profile_stalk_rank h x₁ q x₁, he]
  have aux (a b : ℤ) (hab : a ≤ b) (he : (𝒞 x₁).m.rankAtCenter a = (𝒞 x₁).m.rankAtCenter b) : (𝒫) a = (𝒫) b := by
    apply GradeAuto.equal_of_free_zero (Y := Z₁) (X.r.generalFlag_antitone h X.T.B hab)
    intro y
    apply (X.interval_minor_free h hab y).2.reindex
    apply finCongr
    rw [X.profile_eq h x₁ y a, X.profile_eq h x₁ y b, he, Nat.sub_self]
  intro he
  rcases le_total p q with hpq | hqp
  · exact aux p q hpq he
  · exact (aux q p hqp he.symm).symm

private theorem profile_high (p : ℤ) (hp : B₀ < p) : (𝒞 x₁).m.rankAtCenter p = 0 := by
  let A := (𝒞 x₁).m.q (logCenter (normalAxes (𝒞 x₁).n (𝒞 x₁).C.dim) (𝒞 x₁).s)
  have he : A.fil p = ⊥ := bot_unique
    ((A.pos.anti (show B₀ + 1 ≤ p by omega)).trans A.pos.bot.le)
  change finrank ℂ (A.fil p) = 0
  rw [he,finrank_bot]

/-- A single numerical test, with no extension or trivialization hypothesis. -/
theorem profile_flag_bot_iff (p : ℤ) : (𝒫) p = ⊥ ↔ (𝒞 x₁).m.rankAtCenter p = 0 := by
  have hu : B₀ < B₀ + 1 := by omega
  have he := X.profile_flag_eq_iff h x₁ p (B₀ + 1)
  rw [X.r.generalFlag_bot h X.T.B hu, X.profile_high h x₁ _ hu] at he
  exact he

theorem profile_flag_top_iff (p : ℤ) : (𝒫) p = ⊤ ↔ (𝒞 x₁).m.rankAtCenter p = k₀ := by
  have he := X.profile_flag_eq_iff h x₁ p 0
  rw [X.r.generalFlag_top h X.T.B (le_refl 0), (𝒞 x₁).rankAtCenter_of_nonpos (le_refl 0)] at he
  exact he

/-- The last nonzero position (zero by convention for a zero representation). -/
def profileHeight : ℤ := GradeAuto.last (B₀) (𝒞 x₁).m.rankAtCenter

/-- Window with the actual highest occupied position at the last index. -/
def profileStart : ℤ := X.profileHeight h x₁ - d₀

theorem profileHeight_bounds : 0 ≤ (X.profileHeight h x₁) ∧ (X.profileHeight h x₁) ≤ B₀ :=
  GradeAuto.bounds (B₀) (𝒞 x₁).m.rankAtCenter (mul_nonneg (by decide) (width_nonneg I))

theorem profileHeight_eq (y : (Z₁).ratPt) : X.profileHeight h y = (X.profileHeight h x₁) := by
  unfold profileHeight
  rw [funext (X.profile_eq h x₁ y)]

theorem profile_le_height {p : ℤ} (hp : 0 < (𝒞 x₁).m.rankAtCenter p) : p ≤ (X.profileHeight h x₁) :=
  GradeAuto.le_last (B₀) (𝒞 x₁).m.rankAtCenter (mul_nonneg (by decide) (width_nonneg I)) (X.profile_high h x₁) hp

/-- All upper steps actually vanish, even if the highest multiplicity is not one. -/
theorem profile_above {p : ℤ} (hp : (X.profileHeight h x₁) < p) :
    (𝒫) p = ⊥ ∧ ∀ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter p = 0 := by
  have hz : (𝒞 x₁).m.rankAtCenter p = 0 := GradeAuto.above (B₀) (𝒞 x₁).m.rankAtCenter (mul_nonneg (by decide) (width_nonneg I))
    (X.profile_high h x₁) hp
  exact ⟨(X.profile_flag_bot_iff h x₁ p).mpr hz, fun y ↦ (X.profile_eq h x₁ y p).trans hz⟩

/-- In exactly the form required by the terminal block comparison, with no
hypothesis on the top multiplicity, even in the zero-dimensional case. -/
theorem profile_above_last : ∃ y : (Z₁).ratPt,
    (𝒞 y).m.rankAtCenter ((X.profileStart h x₁) + ((Fin.last (l+1)).val : ℤ) + 1) = 0 := by
  rw [Fin.val_last, profileStart, sub_add_cancel]
  exact ⟨x₁, (X.profile_above h x₁ (lt_add_one (X.profileHeight h x₁))).2 x₁⟩

/-- The identity commutes with every chart fixer. Thus a nonzero original
space already forces a nonempty marked profile. -/
theorem profile_zero_pos [Nontrivial H] : 0 < (𝒞 x₁).m.rankAtCenter 0 := by
  let K := Commutant (J := J) G H F.A F.q F.i₀
  let u : K := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : H)
  have : Nontrivial K := ⟨⟨u,0,fun e ↦ hv (congrArg (fun T : K ↦ T.val v) e)⟩⟩
  rw [(𝒞 x₁).rankAtCenter_of_nonpos (le_refl 0), Module.finrank_baseChange]
  exact Module.finrank_pos (R := ℝ) (M := K)

theorem profileHeight_pos_of_pos {a : ℤ} (ha : 0 < (𝒞 x₁).m.rankAtCenter a) : 0 < (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) := by
  apply GradeAuto.last_pos (B₀) (𝒞 x₁).m.rankAtCenter
  rcases le_total 0 a with h0 | h0
  · exact ha.trans_le ((𝒞 x₁).rankAtCenter_anti h0)
  · rwa [(𝒞 x₁).rankAtCenter_of_nonpos (le_refl 0), ← (𝒞 x₁).rankAtCenter_of_nonpos h0]

theorem profileHeight_pos [Nontrivial H] : 0 < (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) :=
  GradeAuto.last_pos (B₀) (𝒞 x₁).m.rankAtCenter (X.profile_zero_pos h x₁)

/-- The strict cut characterizes every zero step, at the level of subsheaves. -/
theorem profile_cut [Nontrivial H] (p : ℤ) : (𝒫) p = ⊥ ↔ (X.profileHeight h x₁) < p := by
  refine ⟨fun he ↦ lt_of_not_ge fun hp ↦ ?_, fun hp ↦ (X.profile_above h x₁ hp).1⟩
  have hle := (𝒞 x₁).rankAtCenter_anti hp
  rw [(X.profile_flag_bot_iff h x₁ p).mp he] at hle
  exact (X.profileHeight_pos h x₁).not_ge hle

/-- Normalizing a rank-one plateau does not change the top subobject. -/
theorem profile_normalize {a : ℤ} (ha : (𝒞 x₁).m.rankAtCenter a = 1) :
    a ≤ (X.profileHeight h x₁) ∧ (𝒫) a = (𝒫) (X.profileHeight h x₁) ∧ (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) = 1 := by
  have hp : 0 < (𝒞 x₁).m.rankAtCenter a := ha.symm ▸ Nat.one_pos
  have hle := X.profile_le_height h x₁ hp
  have ht := X.profileHeight_pos_of_pos h x₁ hp
  have he : (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) = 1 := le_antisymm (((𝒞 x₁).rankAtCenter_anti hle).trans_eq ha) ht
  exact ⟨hle, (X.profile_flag_eq_iff h x₁ _ _).mpr (ha.trans he.symm), he⟩

/-- The height is the unique endpoint with a line and zero successor. This
also detects the exact obstruction if the highest multiplicity exceeds one. -/
theorem profile_strict_iff (j : ℤ) :
    X.WeightTop h j ∧ (𝒫) (j + d₀ + 1) = ⊥ ↔ j = (X.profileStart h x₁) ∧ (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) = 1 := by
  constructor
  · rintro ⟨⟨y,hy⟩,hz⟩
    rw [Fin.val_last, X.profile_eq h x₁ y] at hy
    obtain ⟨hle,_,ht⟩ := X.profile_normalize h x₁ hy
    have hu : (X.profileHeight h x₁) < j + d₀ + 1 := by
      by_contra! hle'
      have h' := (𝒞 x₁).rankAtCenter_anti hle'
      rw [ht, (X.profile_flag_bot_iff h x₁ _).mp hz] at h'
      exact Nat.not_succ_le_zero 0 h'
    exact ⟨by unfold profileStart; omega, ht⟩
  · rintro ⟨rfl,ht⟩
    refine ⟨⟨x₁,?_⟩,?_⟩
    · rwa [Fin.val_last,profileStart,sub_add_cancel]
    · rw [profileStart,sub_add_cancel]
      exact (X.profile_above h x₁ (lt_add_one (X.profileHeight h x₁))).1

/-- A top line in any window can be moved canonically to the strict cut.
In particular this applies to a line obtained by a Hodge-theoretic test. -/
theorem profile_top_iff : (∃ j, X.WeightTop h j) ↔ (𝒞 x₁).m.rankAtCenter (X.profileHeight h x₁) = 1 := by
  constructor
  · rintro ⟨j,y,hy⟩
    rw [X.profile_eq h x₁ y] at hy
    exact (X.profile_normalize h x₁ hy).2.2
  · exact fun ht ↦ ⟨(X.profileStart h x₁), ((X.profile_strict_iff h x₁ (X.profileStart h x₁)).mpr ⟨rfl,ht⟩).1⟩

/-- Only the jumps of one nonempty upper tail need to be simple. In
particular, there is no bound on the multiplicities strictly below `a`. -/
theorem profile_top_of_tail {a : ℤ} (ha : 0 < (𝒞 x₁).m.rankAtCenter a)
    (hs : ∀ q : ℤ, a ≤ q → 0 ≤ q → q ≤ B₀ → (𝒞 x₁).m.rankAtCenter q - (𝒞 x₁).m.rankAtCenter (q+1) ≤ 1) :
    X.WeightTop h (X.profileStart h x₁) := by
  obtain ⟨hl,hu⟩ := X.profileHeight_bounds h x₁
  have he := hs (X.profileHeight h x₁) (X.profile_le_height h x₁ ha) hl hu
  rw [(X.profile_above h x₁ (lt_add_one (X.profileHeight h x₁))).2 x₁, Nat.sub_zero] at he
  refine ⟨x₁,?_⟩
  rw [Fin.val_last,profileStart,sub_add_cancel]
  exact le_antisymm he (X.profileHeight_pos_of_pos h x₁ ha)

/-- No nonemptiness or rank-one witness is needed for the original nonzero
representation. The test concerns only the finitely many differences in the
actual window, including its last jump to zero. -/
theorem profile_top [Nontrivial H]
    (hs : ∀ q : ℤ, (X.profileStart h x₁) ≤ q → 0 ≤ q → q ≤ (X.profileHeight h x₁) → (𝒞 x₁).m.rankAtCenter q - (𝒞 x₁).m.rankAtCenter (q+1) ≤ 1) :
    X.WeightTop h (X.profileStart h x₁) := by
  have hj : (X.profileStart h x₁) ≤ (X.profileHeight h x₁) := sub_le_self _ (by positivity)
  have hp := (X.profileHeight_pos h x₁).trans_le ((𝒞 x₁).rankAtCenter_anti hj)
  apply X.profile_top_of_tail h x₁ hp
  intro q hq h0 _
  rcases le_or_gt q (X.profileHeight h x₁) with hqt | hqt
  · exact hs q hq h0 hqt
  rw [(X.profile_above h x₁ hqt).2 x₁, Nat.zero_sub]
  exact Nat.zero_le _

/-- The same single-centre test also discharges global generation in the
real `weightFlag`. Negative steps outside the effective range cost no test. -/
theorem profile_ambient [Nontrivial H]
    (hs : ∀ q : ℤ, (X.profileStart h x₁) ≤ q → 0 ≤ q → q ≤ (X.profileHeight h x₁) → (𝒞 x₁).m.rankAtCenter q - (𝒞 x₁).m.rankAtCenter (q+1) ≤ 1) :
    (X.weightFlag h (X.profileStart h x₁) (X.weightBounds_arbitrary h (X.profileStart h x₁)) (X.profile_top h x₁ hs)).Ambient := by
  apply X.weight_ambient_of_small
  intro i
  refine ⟨x₁,?_⟩
  let p := (X.profileStart h x₁) + (i.val : ℤ)
  have he : (X.profileStart h x₁) + (i.succ.val : ℤ) = p + 1 := by
    rw [Fin.val_succ,Nat.cast_succ,← add_assoc]
  unfold weightJump
  rw [he,Fin.val_castSucc]
  change (𝒞 x₁).m.rankAtCenter p - (𝒞 x₁).m.rankAtCenter (p+1) ≤ 1
  rcases le_or_gt 0 p with hp | hp
  · exact hs p (le_add_of_nonneg_right (by positivity)) hp (by
      unfold p profileStart
      have := i.isLt
      omega)
  rw [(𝒞 x₁).rankAtCenter_of_nonpos hp.le,
    (𝒞 x₁).rankAtCenter_of_nonpos (show p+1 ≤ 0 by omega),Nat.sub_self]
  exact Nat.zero_le _

/-- For windows reaching zero the starting step is already full, not just
of maximal rank within the truncation. -/
theorem profile_bottom (hlen : (X.profileHeight h x₁) ≤ d₀) :
    (𝒫) (X.profileStart h x₁) = ⊤ ∧ ∀ y : (Z₁).ratPt, (𝒞 y).m.rankAtCenter (X.profileStart h x₁) = k₀ := by
  have hj : (X.profileStart h x₁) ≤ 0 := sub_nonpos.mpr hlen
  exact ⟨X.r.generalFlag_top h X.T.B hj, fun y ↦ (𝒞 y).rankAtCenter_of_nonpos hj⟩

#print axioms profile_stalk_rank
#print axioms profile_flag_eq_iff
#print axioms profile_flag_bot_iff
#print axioms profile_flag_top_iff
#print axioms profileHeight_eq
#print axioms profile_above
#print axioms profile_above_last
#print axioms profile_zero_pos
#print axioms profile_cut
#print axioms profile_normalize
#print axioms profile_strict_iff
#print axioms profile_top_iff
#print axioms profile_top_of_tail
#print axioms profile_top
#print axioms profile_ambient
#print axioms profile_bottom
end Positive.Active.SelectedFrame.SectionModel
end

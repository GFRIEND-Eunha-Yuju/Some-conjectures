import DengBaseTwist
import DengSheetLine

/-! # Bigness of the compared line on a compactified sheet

The comparison is effective in the direction `N / μ* M'`. The divisor below
is the reduced selected divisor, not the full inverse image. At a chosen
degree the ramification estimate pays for only a bounded range of twists.
For a fixed sheet one can instead absorb any fixed line in high degrees.
No identification of prolongations of powers with powers of prolongations
is needed.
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
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  SheetModel.integral SheetModel.proj SheetModel.smooth

namespace Deng.PowerBig

/-- Each complete block of `d` degrees pays for one copy of `R`. There are
only finitely many remainder lines, so a fixed additional `Q` is absorbed in
all sufficiently large degrees, not just in the multiples of `d`. -/
theorem eventually_div_blocks {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
    [QuasiSeparatedSpace X] {U : ℕ → X.Line} {d : ℕ} {R : X.Line}
    (hm : ∀ i j, Eff (U (i+j) / (U i * U j))) (hd : 0 < d) (hb : Big (U d / R)) (Q : X.Line) :
    ∀ᶠ n : ℕ in atTop, Big (U n / (R ^ (n/d) * Q)) := by
  have ht : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*d)] with n hn using (Nat.le_div_iff_mul_le hd).mpr hn
  have hall : ∀ᶠ q : ℕ in atTop, ∀ r : Fin d, Big ((U d / R) ^ q / (Q / U r.val)) := by
    apply eventually_all.mpr
    intro r
    filter_upwards [eventually_big_log hb (Q / U r.val)] with q hq using hq.2.1
  filter_upwards [ht.eventually hall] with n hn
  have h := hn ⟨n%d, Nat.mod_lt n hd⟩
  change Big ((U d / R) ^ (n/d) / (Q / U (n%d))) at h
  rw [div_pow, div_div_eq_mul_div, div_mul_eq_mul_div, ← div_mul_eq_div_div] at h
  have g := repeated hm d (n/d) (n%d)
  rw [Nat.div_add_mod] at g
  have b := h.mul_eff g
  rwa [mul_comm, div_mul_div_cancel] at b

#print axioms eventually_div_blocks
end Deng.PowerBig

namespace SheetModel
variable {O A : SchFT ℂ} {W : WindowCompletion O} {π : A ⟶ O} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
    (D : SheetModel π W.j test m) {M' : W.T.X.Line} {N Q : D.Z.X.Line}

/-- A single étale point suffices; the compactified map need not be finite. -/
theorem big_pull_of_big (hb : Big M') : Big (D.μ.hom.lineMap M') := by
  have := dominant_of_etale_point D.point
  have := QuasiCompact.compactSpace_of_compactSpace W.T.π
  have := quasiSeparatedSpace_of_quasiSeparated W.T.π
  have := QuasiCompact.compactSpace_of_compactSpace D.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated D.Z.π
  apply hb.pull_algebraic D.μ.hom
  let := D.μ.hom.mapFn.toAlgebra
  have := finite_mapFn_of_etale_point D.point
  exact Algebra.IsAlgebraic.of_finite _ _

/-- The same twist can be subtracted after the effective comparison. -/
theorem big_div_of_pull_eff (hb : Big (D.μ.hom.lineMap M' / Q))
    (he : Eff (N / D.μ.hom.lineMap M')) : Big (N / Q) := by
  have h := hb.mul_eff he
  rwa [mul_comm, div_mul_div_cancel] at h

theorem big_of_pull_eff (hb : Big M') (he : Eff (N / D.μ.hom.lineMap M')) : Big N := by
  have h := (D.big_pull_of_big hb).mul_eff he
  rwa [mul_comm, div_mul_cancel] at h

/-- Before packaging the deep cover the precise depth requirement is `k*s ≤ m`. -/
theorem big_boundary_of_pull_eff {s k : ℕ} (hs : 0 < s)
    (hb : Big (M' ^ s / boundaryLine W.edge)) (hk : k * s ≤ m)
    (he : Eff (N / D.μ.hom.lineMap M')) : Big (N / boundaryLine D.boundary.divisor ^ k) :=
  D.big_div_of_pull_eff (D.twist_big W.snc.nc hs hb hk) he

/-- Pull back the *base* multiplication sections along the dominant map. This
requires no family of extensions or multiplication maps on the sheet. -/
theorem eventually_big_pull {U : ℕ → W.T.X.Line} {d : ℕ} (hd : 0 < d) (hb : Big (U d))
    (hm : ∀ i j, Eff (U (i+j) / (U i * U j))) (Q : D.Z.X.Line) :
    ∀ᶠ n in atTop, Big (D.μ.hom.lineMap (U n) / Q) := by
  have := dominant_of_etale_point D.point
  have := QuasiCompact.compactSpace_of_compactSpace D.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated D.Z.π
  refine PowerBig.eventually_div (M := fun i => D.μ.hom.lineMap (U i)) ?_ hd
    (D.big_pull_of_big hb) Q
  intro i j
  simpa only [map_div, map_mul] using (hm i j).pull D.μ.hom

/-- One cannot interchange the twist and degree quantifiers on a nontrivial
sheet: already the choice `Q = N` would force the trivial line to be big. -/
theorem not_big_all_twists [Nontrivial D.Z.X] (N : D.Z.X.Line) :
    ¬ ∀ Q : D.Z.X.Line, Big (N / Q) := by
  intro hall
  have := IsProjective.isProper D.Z.π
  exact not_big_one D.Z.π (by simpa only [div_self'] using hall N)

#print axioms not_big_all_twists
#print axioms big_pull_of_big
#print axioms big_div_of_pull_eff
#print axioms big_of_pull_eff
#print axioms big_boundary_of_pull_eff
#print axioms eventually_big_pull
end SheetModel

namespace SelectedFrame
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

namespace Restriction.Twisted
variable {W : WindowCompletion P.O} {r : F.Restriction} {M' : W.T.X.Line} {l : ℕ}
    (T : r.Twisted W M' l) {N : T.B.Z.X.Line}
local notation "E" => boundaryLine T.B.boundary.divisor

/-- At the very same tensor degree, including both endpoints `0` and `l+1`. -/
theorem big_div_boundary_of_eff (he : Eff (N / T.B.μ.hom.lineMap M')) {k : ℕ} (hk : k ≤ l + 1) :
    Big (N / E ^ k) :=
  T.B.big_div_of_pull_eff (T.big k hk) he

theorem big_of_eff (he : Eff (N / T.B.μ.hom.lineMap M')) : Big N := by
  simpa only [pow_zero, div_one] using T.big_div_boundary_of_eff he (Nat.zero_le (l+1))

theorem big_sub_boundary_of_eff (he : Eff (N / T.B.μ.hom.lineMap M')) : Big (N / E) := by
  simpa only [pow_one] using T.big_div_boundary_of_eff he (Nat.succ_pos l)

/-- The two twists used in the Higgs construction, for the target itself. -/
theorem two_big_of_eff (he : Eff (N / T.B.μ.hom.lineMap M')) :
    Big (N / E ^ l) ∧ Big (N / E ^ l / E) := by
  refine ⟨T.big_div_boundary_of_eff he (Nat.le_succ l), ?_⟩
  simpa only [pow_succ, div_mul_eq_div_div] using T.big_div_boundary_of_eff he le_rfl

/-- Ordinary powers of a single compared extension. The threshold can depend
on the chosen line `Q` and the fixed sheet. -/
theorem eventually_big_pow_of_eff (he : Eff (N / T.B.μ.hom.lineMap M'))
    {k : ℕ} (hk : k ≤ l + 1) (Q : T.B.Z.X.Line) :
    ∀ᶠ q : ℕ in atTop, Big (N ^ q / (E ^ (k*q) * Q)) := by
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated T.B.Z.π
  filter_upwards [eventually_big_log (T.big_div_boundary_of_eff he hk) Q] with q hq
  rw [pow_mul, div_mul_eq_div_div, ← div_pow]
  exact hq.2.1

/-- In contrast to `eventually_big_pow_of_eff`, these are the actual marked
prolongations in all degrees. A single comparison in degree `d > 0` suffices.
For `k = 0` this is the arbitrary fixed twist statement. -/
theorem eventually_big_prolongations_of_eff {d : ℕ} {U : ℕ → T.B.Z.X.Line}
    {K : HolLine (Off T.B.boundary.divisor)} {v : Off T.B.boundary.divisor → ℝ}
    (hv : ∀ p, 0 < v p)
    (hu : ∀ n, Prolongs T.B.boundary.divisor (K ^ n) (v ^ n) (U n))
    (hd : 0 < d) (he : Eff (U d / T.B.μ.hom.lineMap M'))
    {k : ℕ} (hk : k ≤ l + 1) (Q : T.B.Z.X.Line) :
    ∀ᶠ n : ℕ in atTop, Big (U n / (E ^ (k * (n/d)) * Q)) := by
  have := QuasiCompact.compactSpace_of_compactSpace T.B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated T.B.Z.π
  obtain ⟨p⟩ := MetricCocycle.exists_off T.B.active_snc
  have hm (i j : ℕ) : Eff (U (i+j) / (U i * U j)) :=
    Prolongs.power_eff T.B.active_snc hv p (hu i) (hu j) (hu _)
  simpa only [pow_mul] using PowerBig.eventually_div_blocks hm hd (T.big_div_boundary_of_eff he hk) Q

#print axioms eventually_big_prolongations_of_eff
#print axioms big_div_boundary_of_eff
#print axioms big_of_eff
#print axioms big_sub_boundary_of_eff
#print axioms two_big_of_eff
#print axioms eventually_big_pow_of_eff
end Restriction.Twisted

namespace GriffithsPatch
variable (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O} {m : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
    (D : SheetModel π W.j test m)

/-- Fix the sheet and `Q` first. In each sufficiently high degree it suffices
to compare a single target line with *any* marked base prolongation of that
degree. No sheet estimate, nor compatibility between target lines, is used. -/
theorem eventually_big_sheet (hg : BaseEstimate h W) (hb : BaseBig h W) (Q : D.Z.X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ M' : W.T.X.Line, BasePower h W n M' →
      ∀ N : D.Z.X.Line, Eff (N / D.μ.hom.lineMap M') → Big (N / Q) := by
  obtain ⟨U,hu,hm,_⟩ := baseFamily h W hg
  obtain ⟨d,B,hd,hB,hbig⟩ := hb
  have hU := hbig.of_isomorphic (BasePower.unique h W hB (hu d))
  filter_upwards [D.eventually_big_pull hd hU hm Q] with n hn
  intro M' hM N he
  apply D.big_div_of_pull_eff _ he
  rw [div_eq_mul_inv] at hn ⊢
  have e := D.μ.hom.map𝒪.isomorphic_lineMap (BasePower.unique h W (hu n) hM)
  exact hn.of_isomorphic (e.mul (.refl _))

/-- If the sheet varies with the tensor degree, the simultaneous conclusion
is for the prescribed boundary range. The weight and initial quotient may
both be chosen *after* choosing the base degree. -/
theorem eventual_compared_twists (r : F.Restriction) (hg : BaseEstimate h W) (hb : BaseBig h W) :
    ∀ᶠ n : ℕ in atTop, ∃ M' : W.T.X.Line,
      0 < n ∧ BasePower h W n M' ∧ Big (M' / boundaryLine W.edge) ∧
      ∀ (l : ℕ) (start : FiniteImage (F.C.loopGroup r.b)),
        ∃ T : r.Twisted W M' l, T.s = 1 ∧ T.q.map.ker ≤ start.map.ker ∧
          ∀ N : T.B.Z.X.Line, Eff (N / T.B.μ.hom.lineMap M') →
            Big N ∧ Big (N / boundaryLine T.B.boundary.divisor) ∧
              ∀ k ≤ l + 1, Big (N / boundaryLine T.B.boundary.divisor ^ k) := by
  filter_upwards [eventually_gt_atTop 0, eventual_twisted h W r hg hb] with n hn ht
  obtain ⟨M',hM,hbig,hs⟩ := ht
  refine ⟨M',hn,hM,hbig,fun l start => ?_⟩
  obtain ⟨T,h1,hle⟩ := hs l start
  exact ⟨T,h1,hle,fun _ he => ⟨T.big_of_eff he, T.big_sub_boundary_of_eff he,
    fun _ hk => T.big_div_boundary_of_eff he hk⟩⟩

#print axioms eventual_compared_twists
#print axioms eventually_big_sheet
end GriffithsPatch
end SelectedFrame
end Positive.Active
end

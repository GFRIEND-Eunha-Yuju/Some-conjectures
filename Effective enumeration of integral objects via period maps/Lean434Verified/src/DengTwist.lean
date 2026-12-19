import RegularModel
import HiggsBoundaryChoice

/-! # The two big twists at the end of Step 2 of Deng, Theorem 6.1

Fix the base line and the weight before the reduction. The same finite
quotient works for the twists by every k from zero to weight plus one.
The calculation uses the actual reduced active divisor on the chosen sheet.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
open TransverseOrders BoundaryDetection Scheme.IdealSheafData
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m l s k : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}

namespace SheetModel
variable (B : SheetModel π j test m)

def twist (D : Y.X.Line) (k : ℕ) : B.Z.X.Line :=
  B.μ.hom.lineMap D / boundaryLine B.boundary.divisor ^ k

/-- The depth may be larger than required. -/
theorem effective (h : NC Y.π (Set.range j.hom)ᶜ) (hk : k ≤ m) :
    Eff (B.μ.hom.lineMap (boundaryLine (Set.range j.hom)ᶜ) /
      boundaryLine B.boundary.divisor ^ k) := by
  have := B.integral
  apply effective_of_ideal B.μ.hom h B.boundary.crossings (exists_off_snc B.snc)
  refine B.ram.trans ?_
  rw [le_iff_stalk]
  intro x
  rw [stalk_pow,stalk_pow]
  exact Ideal.pow_le_pow_right hk

variable [IsIntegral Y.X] {D : Y.X.Line}

/-- A numerical threshold on the base, with no estimate on the Hodge
bundles of the cover, suffices for bigness of the twists. -/
theorem twist_big (h : NC Y.π (Set.range j.hom)ᶜ) (hs : 0 < s)
    (hb : Big (D ^ s / boundaryLine (Set.range j.hom)ᶜ)) (hk : k * s ≤ m) :
    Big (B.twist D k) := by
  have := B.integral
  have := B.proj
  have := dominant_of_etale_point B.point
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have := QuasiCompact.compactSpace_of_compactSpace B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated B.Z.π
  have ha : letI := B.μ.hom.mapFn.toAlgebra; Algebra.IsAlgebraic Y.X.Fn B.Z.X.Fn := by
    let := B.μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point B.point
    exact Algebra.IsAlgebraic.of_finite _ _
  have hp := hb.pull_algebraic B.μ.hom ha
  rw [map_div,map_pow] at hp
  have ht := hp.mul_eff (B.effective h hk)
  rw [div_mul_div_cancel,pow_mul,← div_pow] at ht
  exact ht.of_pow hs

omit [IsIntegral Y.X] in
/-- The comparison exponent can be selected *after* the model, provided it
is within the available range of twists. -/
theorem sheet_of_twist (hk : 0 < k) (hb : Big (B.twist D k)) (cmp : B.Comparison D k) :
    GeneralTypeSheet A := by
  have := B.integral
  have h := Approximable.big_mul_pow cmp hb 1
  unfold twist at h
  rw [pow_one,logCanonical,mul_pow,mul_comm,div_mul_div_cancel,mul_div_cancel_right] at h
  refine ⟨B.C,B.Z,B.irr,B.smooth,B.integral,B.proj,B.v,B.w,B.op,B.inc,B.dense,?_⟩
  rw [← B.μ.over]; exact h.of_pow hk
end SheetModel

attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (r : F.Restriction) (W : WindowCompletion P.O)

/-- A simultaneous choice of cover, sheet and split. The auxiliary line
and its additional boundary twist are both big, for any prescribed weight. -/
structure Twisted (D : W.T.X.Line) (l : ℕ) where
  s : ℕ
  pos : 0 < s
  q : FiniteImage (F.C.loopGroup r.b)
  A : SchFT ℂ
  π : A ⟶ P.O
  B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) ((l + 1) * s)
  inertia : PreservesInertia (matrices W.tori.hs W.tori.support r.monodromy) ((l + 1) * s) q
  free : TorsionFreeKernel q
  real : Realizes r.monodromy q π
  on_sheet : TorsionFreeOn r.monodromy (B.v ≫ π)
  big : ∀ k ≤ l + 1, Big (B.twist D k)

theorem twisted (D : W.T.X.Line) (hD : Big D) (l : ℕ)
    (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ T : r.Twisted W D l, T.q.map.ker ≤ start.map.ker := by
  have := IsProjective.isProper W.T.π
  have := QuasiCompact.compactSpace_of_compactSpace W.T.π
  have := quasiSeparatedSpace_of_quasiSeparated W.T.π
  obtain ⟨s,hs,hb,_⟩ := (eventually_big_log hD (boundaryLine (Set.range W.j.hom)ᶜ)).exists
  obtain ⟨q,A,π,B,le,sep,free,real,tf⟩ := r.deep_model W.tori.hs W.tori.support ((l+1)*s) start
  exact ⟨⟨s,hs,q,A,π,B,sep,free,real,tf,
    fun _ hk => B.twist_big W.snc.nc hs hb (Nat.mul_le_mul_right s hk)⟩,le⟩

theorem exists_twisted {D : W.T.X.Line} (hD : Big D) (l : ℕ) : Nonempty (r.Twisted W D l) := by
  obtain ⟨T,_⟩ := r.twisted W D hD l (ofHom (1 : F.C.loopGroup r.b →* Multiplicative (ZMod 1)))
  exact ⟨T⟩

variable {r W} {D : W.T.X.Line}

theorem Twisted.two_big (T : r.Twisted W D l) :
    Big (T.B.twist D l) ∧ Big (T.B.twist D l / boundaryLine T.B.boundary.divisor) := by
  refine ⟨T.big l (by omega),?_⟩
  simpa only [SheetModel.twist,pow_succ,div_mul_eq_div_div] using
    T.big (l + 1) le_rfl

theorem Twisted.sheet (T : r.Twisted W D l) (hk : 0 < k) (bound : k ≤ l + 1)
    (cmp : T.B.Comparison D k) : r.HasSheet :=
  ⟨T.q,T.A,T.π,T.real,T.B.sheet_of_twist hk (T.big k bound) cmp⟩

#print axioms SheetModel.effective
#print axioms SheetModel.twist_big
#print axioms SheetModel.sheet_of_twist
#print axioms twisted
#print axioms exists_twisted
#print axioms Twisted.two_big
#print axioms Twisted.sheet
end SelectedFrame.Restriction
end Positive.Active
end

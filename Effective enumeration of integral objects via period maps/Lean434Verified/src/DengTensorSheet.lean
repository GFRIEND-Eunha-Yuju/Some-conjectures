import DengTensorCriterion

/-! # Ordinary cotangent criterion on the actual finite sheet

The two geometric inputs only refer to the chosen model, and the quotient
test needs a single line fixed before determining the last nonzero order.
No choice of line-valued projections of differentials is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ : ℕ}
  {E M : ModSh.{0,0,0} X.𝒪} {H : X.Line}

variable [IsIntegral X] {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- A single predetermined big line A suffices in the quotient test.
This can be the original twist rather than any of its later powers. -/
theorem Chain.big_of_tensor_tests [IsProper π] (h : SNCN π D n) (hi : i ≠ 0)
    (hH : Big (H / boundaryLine D ^ ℓ)) (hlen : C.p₀ ≤ ℓ)
    (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod (genericPoint X),
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v)
    {A : X.Line} (hA : Big A) (hcan : CanonicalTest π) (hq : QuotientTest π A) :
    Big (canonical π) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact big_of_subsingleton _
  | inr _ =>
    obtain ⟨m,hm,g,hg⟩ := Chain.ample_ordinary_tensor (C := C) h hi hH hlen hpiece hweak A
    exact big_of_ordinary_tensor h.dim.cot hm hA g hg hcan hq

#print axioms Chain.big_of_tensor_tests
end Positive.Active.Deng
open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

/-- At any positive dimension we can prescribe the source, without
assuming either of the two numerical positivity inputs. -/
theorem Twisted.ordinary_inclusion (T : r.Twisted W D l) [Nontrivial T.B.Z.X]
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (hweak : ∀ k, (Chain.ofGrading C).Last i k →
      DualTests ((Chain.ofGrading C).θ k).ker.mod) (A : T.B.Z.X.Line) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : A.toMod.Hom (power (cotangent T.B.Z.π) m),
      ∀ x, Function.Injective (g x) := by
  have := T.B.proj
  have : IsProper T.B.Z.π := IsProjective.isProper T.B.Z.π
  have hbig := T.big l (by omega)
  obtain ⟨m,hm,g,hg⟩ := Chain.ample_ordinary_tensor (C := Chain.ofGrading C)
    (sncn_of_dim T.B.active_snc) hi hbig hlen (fun k hk => grading_piece_vb C hb k hk.1)
    (fun k hk => (hweak k hk).diagonalAt hbig) A
  exact ⟨m,hm,g,line_injective g hg⟩

/-- The case of a single point uses neither test. In higher dimension
neither the initial map, weak positivity nor the two tests are inferred
from the existence of the cover alone. -/
theorem Twisted.sheet_of_tensor_tests (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (hweak : ∀ k, (Chain.ofGrading C).Last i k →
      DualTests ((Chain.ofGrading C).θ k).ker.mod)
    (hcan : CanonicalTest T.B.Z.π) (hq : QuotientTest T.B.Z.π (T.B.twist D l)) : r.HasSheet := by
  have := T.B.proj
  have : IsProper T.B.Z.π := IsProjective.isProper T.B.Z.π
  refine ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,?_⟩
  have hbig := T.big l (by omega)
  exact Chain.big_of_tensor_tests (C := Chain.ofGrading C) (sncn_of_dim T.B.active_snc)
    hi hbig hlen (fun k hk => grading_piece_vb C hb k hk.1)
    (fun k hk => (hweak k hk).diagonalAt hbig) hbig hcan hq

#print axioms Twisted.ordinary_inclusion
#print axioms Twisted.sheet_of_tensor_tests
end Positive.Active.SelectedFrame.Restriction
end

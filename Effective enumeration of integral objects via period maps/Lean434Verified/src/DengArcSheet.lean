import DengArcLocal
import DengGenericDerivation
import DengWeakSheet

/-! # General type from ordinary tensors on the actual finite sheet

The arc proof replaces both numerical tests on smooth projective models.
It does not assume weak positivity for an arbitrary Higgs kernel: the terminal
kernel hypothesis and the nonzero initial map are kept explicit.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} [IsProjective π]
    {D : Set X} {m n ℓ : ℕ} {E : ModSh.{0,0,0} X.𝒪} {H : X.Line}

/-- A big line admitting a generically nonzero map into a tensor power of
ordinary differentials forces general type, including in dimension zero. -/
theorem big_of_ordinary_tensor_arc [Smooth π] (hH : Big H)
    (f : H.toMod.Hom (power (cotangent π) m))
    (hf : f (genericPoint X) (1 : X.𝒪 (genericPoint X)) ≠ 0) : Big (canonical π) := by
  obtain ⟨n,hd⟩ := constRdim π
  have hM := (cotangent.vb hd).vb
  obtain ⟨ψ,v,hv⟩ := power_evaluation hM f hf
  let := π.spFn.toAlgebra
  obtain ⟨e,he⟩ := exists_generic_derivation_equiv π
  exact arc_big_of_dual_form hM hH ψ v hv e he

variable {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- No quotient, approximation or determinant-positivity tests. -/
theorem Chain.big_of_kernel_arc (h : SNCN π D n) (hi : i ≠ 0)
    (hH : Big (H / boundaryLine D ^ ℓ)) (hlen : C.p₀ ≤ ℓ)
    (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod (genericPoint X),
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v) : Big (canonical π) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact big_of_subsingleton _
  | inr _ =>
    have := h.snc.smooth
    have := IsProjective.isProper π
    obtain ⟨_,_,_,_,_,_,hbig,g,hg⟩ := Chain.big_ordinary_tensor (C := C) h hi hH hlen hpiece hweak
    exact big_of_ordinary_tensor_arc hbig g hg

#print axioms big_of_ordinary_tensor_arc
#print axioms Chain.big_of_kernel_arc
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

/-- The same smooth projective model produced by the finite quotient is
of general type, not just some auxiliary cover. -/
theorem Twisted.big_of_dual_arc (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (hweak : ∀ k, (Chain.ofGrading C).Last i k →
      DualTests ((Chain.ofGrading C).θ k).ker.mod) : Big (canonical T.B.Z.π) := by
  have := T.B.proj
  have hbig := T.big l (by omega)
  exact Chain.big_of_kernel_arc (C := Chain.ofGrading C) (sncn_of_dim T.B.active_snc)
    hi hbig hlen (fun k hk => grading_piece_vb C hb k hk.1)
    (fun k hk => (hweak k hk).diagonalAt hbig)

/-- Only generation for the actual terminal kernel is used. -/
theorem Twisted.big_of_kernelSpans_arc (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (h : ∀ k, (Chain.ofGrading C).Last i k → T.B.kernelSpans C hb k) : Big (canonical T.B.Z.π) :=
  T.big_of_dual_arc C i hi hlen hb (fun k hk => T.B.dualTests_of_kernelSpans C hb k (h k hk))

theorem Twisted.sheet_of_kernelSpans_arc (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (h : ∀ k, (Chain.ofGrading C).Last i k → T.B.kernelSpans C hb k) : r.HasSheet :=
  ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,T.big_of_kernelSpans_arc C i hi hlen hb h⟩

#print axioms Twisted.big_of_dual_arc
#print axioms Twisted.big_of_kernelSpans_arc
#print axioms Twisted.sheet_of_kernelSpans_arc
end Positive.Active.SelectedFrame.Restriction
end

import DengSymBoundary
import DengSheetLine

/-! # The ordinary cotangent factor at the actual stopping order

Deng, Theorem 6.1, step 3. We clear the boundary *before* applying the
positivity test. Thus one only needs the kernel at the last nonvanishing
order, even when this order is zero. The test on ordinary tensors in
higher dimension is a sufficient input and not a proof of Campana--Păun.
-/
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

/-- A predicate on the actual iterates, with no chosen order in the input. -/
def Chain.Last (C : Chain M E) (i : H.toMod.Hom E) (k : ℕ) : Prop :=
  k ≤ C.p₀ ∧ C.κ i k ≠ 0 ∧ ∀ j, k < j → C.κ i j = 0

theorem Chain.Last.unique {C : Chain M E} {i : H.toMod.Hom E} {j : ℕ}
    (hk : C.Last i k) (hj : C.Last i j) : k = j := by
  exact le_antisymm (le_of_not_gt fun h => hk.2.1 (hj.2.2 k h))
    (le_of_not_gt fun h => hj.2.1 (hk.2.2 j h))

variable {C : Chain (logCotangent π D) E} {i : H.toMod.Hom E}

/-- Keep both the factorization through the possibly singular outgoing
kernel and the equality after multiplication by the actual Cartier section. -/
def Chain.Cleared (C : Chain (logCotangent π D) E) (i : H.toMod.Hom E)
    (h : SNC π D) (ℓ k : ℕ)
    (u : (H / boundaryLine D ^ ℓ).toMod.Hom
      ((C.θ k).ker.mod.tensor (power (cotangent π) k))) : Prop :=
  u ≠ 0 ∧ ∃ v : H.toMod.Hom ((C.θ k).ker.mod.tensor (power (logCotangent π D) k)),
    ((C.θ k).ker.subtype.tensor (.id (power (logCotangent π D) k))).comp v = C.κ i k ∧
    ((ModSh.Hom.id (C.θ k).ker.mod).tensor (powerMap (incl π D) k)).comp u =
      v.comp (boundaryMul h H ℓ)

/-- No positivity or nonvanishing assumption on a differential is used. -/
theorem Chain.Last.clear (hk : C.Last i k) (h : SNCN π D n)
    (hpiece : (C.piece k).VB) (hle : k ≤ ℓ) :
    ∃ u, C.Cleared i h.snc ℓ k u := by
  obtain ⟨v,hv⟩ := C.last_factor i h.logCot.vb (hk.2.2 (k+1) (Nat.lt_succ_self k))
  have hn : v ≠ 0 := by
    intro he
    apply hk.2.1
    rw [← hv,he]
    apply ModSh.Hom.ext
    funext x
    simp
  obtain ⟨u,hu,hu'⟩ := clear_kernel h (C.θ k) hpiece hle v
  exact ⟨u,hu' hn,v,hv,hu⟩

variable [IsIntegral X]

/-- If the unique last term has order zero, the test on its cleared
factor makes the trivial line big. This rules out zero on a nontrivial
proper scheme, with no separate weak positivity assumption at order zero. -/
theorem Chain.big_of_terminal [IsProper π] (h : SNCN π D n) (hi : i ≠ 0)
    (hH : Big (H / boundaryLine D ^ ℓ)) (hlen : C.p₀ ≤ ℓ)
    (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (htest : ∀ k, C.Last i k → ∀ u, C.Cleared i h.snc ℓ k u →
      TerminalTest (canonical π ^ k) u) : Big (canonical π) := by
  cases subsingleton_or_nontrivial X with
  | inl _ => exact big_of_subsingleton _
  | inr _ =>
    obtain ⟨k,hk⟩ : ∃ k, C.Last i k := C.exists_max i hi
    obtain ⟨u,hu⟩ := hk.clear h (hpiece k hk) (hk.1.trans hlen)
    have hb := (htest k hk u hu).big hH
    have hpos : 0 < k := Nat.pos_of_ne_zero fun he => not_big_one π (by simpa [he] using hb)
    exact hb.of_pow hpos

/-- The differential-line condition is automatic for ordinary curves. -/
theorem LineTests.ordinary_curve (h : SNCN π D 1) :
    LineTests (cotangent π) (canonical π) :=
  .of_equiv ((cotangent π).exteriorOne.symm.trans h.dim.cot.detEquiv)

/-- It suffices to supply tests on ordinary differentials, and on only the
last kernel, at a single slope and for the given twist. -/
theorem Chain.big_of_last [IsProper π] (h : SNCN π D n) (hi : i ≠ 0)
    (hH : Big (H / boundaryLine D ^ ℓ)) (hlen : C.p₀ ≤ ℓ)
    (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod (genericPoint X),
      v ≠ 0 → DiagonalAt (H / boundaryLine D ^ ℓ) v)
    (hproj : LineTests (cotangent π) (canonical π)) : Big (canonical π) := by
  refine Chain.big_of_terminal h hi hH hlen hpiece ?_
  intro k hk u hu
  obtain ⟨x,hx⟩ := generic_kernel_tensor (C.θ k) (hpiece k hk)
    (power_vb h.dim.cot.vb k) u hu.1
  exact (hproj.powers k).terminalTest u hx (hweak k hk)

#print axioms Chain.Last.unique
#print axioms Chain.Last.clear
#print axioms Chain.big_of_terminal
#print axioms LineTests.ordinary_curve
#print axioms Chain.big_of_last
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

/-- The quotient, its realization, the common open, and the order-ℓ big
twist are supplied by the same construction. No log-canonical comparison
or lower bound on the dimension of the scheme is assumed. -/
theorem Twisted.sheet_of_last (T : r.Twisted W D l)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Chain (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : C.p₀ ≤ l) (hpiece : ∀ k, C.Last i k → (C.piece k).VB)
    (hweak : ∀ k, C.Last i k → ∀ v : (C.θ k).ker.mod (genericPoint T.B.Z.X),
      v ≠ 0 → DiagonalAt (T.B.twist D l) v)
    (hproj : LineTests (cotangent T.B.Z.π) (canonical T.B.Z.π)) : r.HasSheet := by
  have := T.B.proj
  have : IsProper T.B.Z.π := IsProjective.isProper T.B.Z.π
  refine ⟨T.q,T.A,T.π,T.real,T.B.C,T.B.Z,T.B.irr,T.B.smooth,T.B.integral,T.B.proj,
    T.B.v,T.B.w,T.B.op,T.B.inc,T.B.dense,?_⟩
  exact Chain.big_of_last (C := C) (sncn_of_dim T.B.active_snc) hi (T.big l (by omega))
    hlen hpiece hweak hproj

/-- In dimension one no projection or hypothesis on other outgoing kernels
is required. The only positivity input besides the initial map concerns
the actual last kernel on this cover. -/
theorem Twisted.sheet_of_curve_last (T : r.Twisted W D l)
    (hd : ∀ x, T.B.Z.π.rdim x = 1)
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (hweak : ∀ k, (Chain.ofGrading C).Last i k →
      DualTests ((Chain.ofGrading C).θ k).ker.mod) : r.HasSheet := by
  have hs : SNCN T.B.Z.π T.B.boundary.divisor 1 := ⟨T.B.active_snc,T.B.smooth,hd⟩
  exact T.sheet_of_last (Chain.ofGrading C) i hi hlen
    (fun k hk => grading_piece_vb C hb k hk.1)
    (fun k hk => (hweak k hk).diagonalAt (T.big l (by omega))) (.ordinary_curve hs)

#print axioms Twisted.sheet_of_last
#print axioms Twisted.sheet_of_curve_last
end Positive.Active.SelectedFrame.Restriction
end

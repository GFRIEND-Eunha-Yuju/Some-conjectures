import QuotientLift

/-! # The polarized local system on the quotient window

Use the original descent and its chains to trivialize the fibres pointwise.
Transport is computed by walks, independently of their subdivisions.  Its
comparison with the covering monodromy turns the flat sheets of `QuotientLift`
into parallel coordinates on the same local system.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Hodge.PeriodTransport
open scoped TensorProduct
open Q478.Hodge.HodgeGrading Q478.Twelve.CentralPolarization
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.immersed
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm FinitePatch.qp
  FinitePatch.fin FinitePatch.irr FinitePatch.aff FinitePatch.smT FinitePatch.affT
  FinitePatch.Shrink.baseOpen FinitePatch.Shrink.chartOpen
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

open Q478.Cover
namespace SelectedFrame
attribute [local instance] Restriction.top
variable {F : SelectedFrame G H L f P}
local notation "N" => Commutant (J := J) G H F.A F.q F.i₀

namespace Restriction
variable (r : F.Restriction) {x y z : P.O.ratPt}

/-- Choose an atlas point above each quotient point, keeping the specified basepoint. -/
def anchor (x : P.O.ratPt) : F.B.base ⁻¹' {x} := by
  classical
  exact if e : x = r.o then e.symm ▸ r.x else
    ⟨(F.B.onto x).choose,(F.B.onto x).choose_spec⟩

@[simp] theorem anchor_o : r.anchor r.o = r.x := by simp [anchor]

/-- A label in the actual route group, without finite reduction. -/
def label (γ : Path.Homotopic.Quotient x y) : F.C.loopGroup r.b :=
  r.chains.label F.C.deck F.C.equivariant F.C.covering F.C.laws
    (F.B.travel (r.anchor x) (r.anchor y) γ)

theorem label_of_represents (γ : Path.Homotopic.Quotient x y)
    {w : Walk J.source J.target (F.B.obj (r.anchor x).val) (F.B.obj (r.anchor y).val)}
    (hw : F.B.Represents (r.anchor x) (r.anchor y) γ w) :
    r.label γ = r.chains.label F.C.deck F.C.equivariant F.C.covering F.C.laws w :=
  Window.label_unique F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv r.comparison
    r.chains γ (F.B.travel_spec ..) hw

theorem label_comp (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    r.label (γ.trans δ) = r.label δ * r.label γ := by
  refine (r.label_of_represents _ ((F.B.travel_spec (r.anchor x) (r.anchor y) γ).comp
    (F.B.travel_spec (r.anchor y) (r.anchor z) δ))).trans ?_
  exact r.chains.label_trans F.C.deck F.C.equivariant F.C.covering F.C.laws _ _

@[simp] theorem label_refl (x : P.O.ratPt) : r.label (.refl x) = 1 := by
  have h := r.label_comp (.refl x) (.refl x)
  have hh : r.label (.refl x) * r.label (.refl x) = r.label (.refl x) := by
    simpa using h.symm
  exact mul_eq_right.mp hh

theorem label_loop (γ : FundamentalGroup P.O.ratPt r.o) : r.label γ.toPath = r.monodromy γ := by
  unfold label
  rw [r.anchor_o]
  rfl

def parallel (γ : Path.Homotopic.Quotient x y) : N ≃ₗ[ℝ] N := (r.label γ).val

def parallelC (γ : Path.Homotopic.Quotient x y) : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] (ℂ ⊗[ℝ] N) :=
  LinearEquiv.baseChange ℝ ℂ N N (r.parallel γ)

@[simp] theorem parallel_id (x : P.O.ratPt) : r.parallel (.refl x) = 1 := by
  rw [parallel,r.label_refl]; rfl

theorem parallel_comp (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    r.parallel (γ.trans δ) = (r.parallel γ).trans (r.parallel δ) := by
  rw [parallel,r.label_comp]; rfl

@[simp] theorem parallelC_id (x : P.O.ratPt) : r.parallelC (.refl x) = 1 := by
  rw [parallelC,r.parallel_id,LinearEquiv.baseChange_one]

theorem parallelC_comp (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) :
    r.parallelC (γ.trans δ) = (r.parallelC γ).trans (r.parallelC δ) := by
  rw [parallelC,r.parallel_comp,LinearEquiv.baseChange_trans]; rfl

/-- Real local system on the original quotient, with the original based monodromy. -/
def realLocalSystem : CategoryTheory.Functor (FundamentalGroupoid P.O.ratPt) (ModuleCat ℝ) where
  obj _ := ModuleCat.of ℝ N
  map γ := ModuleCat.ofHom (r.parallel γ).toLinearMap
  map_id x := by
    change ModuleCat.ofHom (r.parallel (.refl x.as)).toLinearMap = _
    rw [r.parallel_id]; rfl
  map_comp γ δ := by
    change ModuleCat.ofHom (r.parallel (Path.Homotopic.Quotient.trans γ δ)).toLinearMap = _
    rw [r.parallel_comp]; rfl

/-- The complexification used for the effective periods. -/
def complexLocalSystem : CategoryTheory.Functor (FundamentalGroupoid P.O.ratPt) (ModuleCat ℂ) where
  obj _ := ModuleCat.of ℂ (ℂ ⊗[ℝ] N)
  map γ := ModuleCat.ofHom (r.parallelC γ).toLinearMap
  map_id x := by
    change ModuleCat.ofHom (r.parallelC (.refl x.as)).toLinearMap = _
    rw [r.parallelC_id]; rfl
  map_comp γ δ := by
    change ModuleCat.ofHom (r.parallelC (Path.Homotopic.Quotient.trans γ δ)).toLinearMap = _
    rw [r.parallelC_comp]; rfl

/-- Change of frame from an arbitrary lift of `x` to the chain at the chosen atlas point. -/
def toAnchor (u : r.v ⁻¹' {x}) : N ≃ₗ[ℝ] N :=
  (F.C.deck.fibre (r.comparison.over (r.anchor x) u).val
    (r.chains.atPt (F.B.obj (r.anchor x).val))
    ((r.comparison.over (r.anchor x) u).property.trans (r.chains.proj _).symm)).choose

theorem toAnchor_spec (u : r.v ⁻¹' {x}) :
    retDeck F.C.Z (r.toAnchor u) (r.comparison.over (r.anchor x) u).val =
      r.chains.atPt (F.B.obj (r.anchor x).val) :=
  (F.C.deck.fibre (r.comparison.over (r.anchor x) u).val
    (r.chains.atPt (F.B.obj (r.anchor x).val))
    ((r.comparison.over (r.anchor x) u).property.trans (r.chains.proj _).symm)).choose_spec

/-- Transport in the descended covering computes the same parallel transport
for every initial frame. -/
theorem toAnchor_transport (γ : Path.Homotopic.Quotient x y) (u : r.v ⁻¹' {x}) :
    r.toAnchor (r.hv.monodromy γ u) = r.parallel γ * r.toAnchor u := by
  let w := F.B.travel (r.anchor x) (r.anchor y) γ
  have hw : F.B.Represents (r.anchor x) (r.anchor y) γ w := F.B.travel_spec ..
  have ht := w.follow_deck F.C.deck F.C.equivariant F.C.covering F.C.laws
    (r.comparison.over (r.anchor x) u) (r.chains.point _) (r.toAnchor u) (r.toAnchor_spec u)
  rw [hw.apply r.comparison F.C.covering F.C.laws r.hv] at ht
  apply F.C.deck.free (r.comparison.over (r.anchor y) (r.hv.monodromy γ u)).val
  change retDeck F.C.Z _ _ = retDeck F.C.Z (_ * _) _
  rw [r.toAnchor_spec,F.C.deck.mul,ht]
  exact (r.chains.label_spec F.C.deck F.C.equivariant F.C.covering F.C.laws w).symm

def coord (u : r.v ⁻¹' {x}) : (ℂ ⊗[ℝ] N) ≃ₗ[ℂ] (ℂ ⊗[ℝ] N) :=
  LinearEquiv.baseChange ℝ ℂ N N (r.toAnchor u)

theorem coord_transport (γ : Path.Homotopic.Quotient x y) (u : r.v ⁻¹' {x}) :
    r.coord (r.hv.monodromy γ u) = (r.coord u).trans (r.parallelC γ) := by
  rw [coord,r.toAnchor_transport,LinearEquiv.baseChange_mul]; rfl

end Restriction
end SelectedFrame
end Positive.Active
end

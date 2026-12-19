import DengGramImage
import DengGradeSections
import DengGradeBounds
import DengGradeResidue

/-! # The interior Hermitian form of the prolonged quotient

The Hilbert coordinates used in the lattice are chosen only by their
norms. Recover the sesquilinear form, identify the subspace killed by
stalk projection, and compute the orthogonal representative in a marking.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct InnerProductSpace
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace Deng.SatSingular.GramPolar
open Higgs.Plucker Q478.Twelve.CentralPolarization GradedFrame BlockRead
open Higgs.Plucker.GeneralSNC.Descent GramTransition

section Polarization
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private theorem recover {E : Type} [AddCommGroup E] [Module ℂ E]
    (c : InnerProductSpace.Core ℂ E) (T : E →ₗ[ℂ] W)
    (hn : ∀ x, ‖T x‖ = Real.sqrt (c.inner x x).re) (x y : E) :
    inner ℂ (T x) (T y) = c.inner x y := by
  let : InnerProductSpace.Core ℂ E := c
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore c.toCore
  let e : E →ₗᵢ[ℂ] W := ⟨T,fun v ↦ (hn v).trans
    (InnerProductSpace.Core.norm_eq_sqrt_re_inner (𝕜 := ℂ) v).symm⟩
  exact e.inner_map_map x y

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} (F : Flag M) (T : V →ₗ[ℂ] W) (hn : ∀ x, ‖T x‖ = hodgeNorm F x)
include hn in
/-- The diagonal Hodge lengths determine every mixed entry. -/
theorem inner_hodge (x y : V) : inner ℂ (T x) (T y) =
    ∑ i ∈ M.steps, (sg i : ℂ) * M.h (F.Q i x) (F.Q i y) := by
  let B (v w : V) := ∑ i ∈ M.steps, (sg i : ℂ) * M.h (F.Q i v) (F.Q i w)
  have hd (v : V) : (B v v).re = hodgeSq F v := by
    simp [B,Complex.re_sum,hodgeSq,Flag.mass_Q]
  let c : InnerProductSpace.Core ℂ V := {
    inner := B
    conj_inner_symm := fun v w ↦ by simp [B,map_sum,M.symm.eq]
    re_inner_nonneg := fun v ↦ by
      change 0 ≤ (B v v).re
      rw [hd]; exact hodgeSq_nonneg _ _
    add_left := fun v w u ↦ by simp [B,mul_add,Finset.sum_add_distrib]
    smul_left := fun v w a ↦ by simp [B,map_smulₛₗ,Finset.mul_sum,mul_left_comm]
    definite := fun v hv ↦ by
      by_contra h
      have he := congrArg Complex.re (show B v v = 0 from hv)
      rw [hd,Complex.zero_re] at he
      exact (hodgeSq_pos F h).ne he.symm }
  exact recover c T (fun v ↦ (hn v).trans (congrArg Real.sqrt (hd v).symm)) x y

include hn in
/-- Only the second argument has to be homogeneous. This includes grades
outside the support of the model and zero-dimensional blocks. -/
theorem inner_grade {p : ℤ} (x : V) {y : V} (hy : y ∈ F.grade p) :
    inner ℂ (T x) (T y) = (sg p : ℂ) * M.h x y := by
  rw [inner_hodge F T hn]
  conv_rhs => rw [← F.sum_Q y,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.h_Q' x (F.Q_mem i y)]
  by_cases he : i = p
  · rw [he]
  · rw [Q_on_grade F i hy,ite_eq_right he]; simp

include hn in
theorem orthogonal_grade {p : ℤ} {x y : V} (hx : x ∈ F.fil (p+1)) (hy : y ∈ F.grade p) :
    inner ℂ (T x) (T y) = 0 := by
  rw [inner_grade F T hn x hy,← F.h_Q' x hy,Flag.Q,sub_apply,
    F.P_eq (F.pos.anti (show p ≤ p+1 by omega) hx),F.P_eq hx,sub_self]
  simp
end Polarization

section Lattice
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (S : GeneralSNC.Descent.System D k)
    (i : Z.ratPt) (z : Off D)
local notation "W₀" => EuclideanSpace ℂ (Fin k)

/-- Express the chosen centre meter in another chart, on all vectors. -/
def chartMeter : Cn k →ₗ[ℂ] W₀ :=
  ((S.chart z.val).meter z.val).comp
    (((S.chart i).basis z.val).trans ((S.chart z.val).basis z.val).symm).toLinearMap

theorem norm_chartMeter (hi : z.val ∈ (S.chart i).U) (v : Cn k) :
    ‖chartMeter S i z v‖ = ‖(S.chart i).meter z.val v‖ :=
  (S.compares i z.val z.val hi (S.center _) z.property).1 v

theorem lattice_chart (hi : z.val ∈ (S.chart i).U) (v : S.bundle z.val) :
    latticeRead S z v = chartMeter S i z (chartEval S i z.val v) := by
  change (S.chart z.val).meter z.val (chartEval S z.val z.val v) =
    (S.chart z.val).meter z.val (((S.chart z.val).basis z.val).symm
      ((S.chart i).basis z.val (chartEval S i z.val v)))
  rw [chartEval_change S hi (S.center z.val) z.property v,LinearEquiv.symm_apply_apply]

variable {P Q : Z.ratPt → Submodule ℂ (Cn k)} (a : S.prolong P ≤ S.prolong Q)

/-- The relation space uses the sheaf kernel, not an assumed fibrewise
exact sequence. In particular no local freeness of the kernel is used. -/
theorem relations_eq (hi : z.val ∈ (S.chart i).U) :
    relations S (S.prolong Q).subtype (GradedFrame.project a) z =
      (stepImage S i P z.val).map (chartMeter S i z) := by
  rw [relations,stepImage,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨⟨w,hw⟩,rfl⟩
    have hm : w ∈ (GradedFrame.project a).ker z.val := hw
    rw [GradedFrame.project,ModSh.Sub.ker_mkQ] at hm
    obtain ⟨u,hu⟩ := hm
    simp only [← hu]
    exact ⟨_,⟨u,rfl⟩,(lattice_chart S i z hi _).symm⟩
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    have hu : ModSh.Sub.inclusion a z.val u ∈ (GradedFrame.project a).ker z.val := by
      rw [GradedFrame.project,ModSh.Sub.ker_mkQ]
      exact ⟨u,rfl⟩
    exact ⟨⟨_,hu⟩,lattice_chart S i z hi _⟩

/-- The Hilbert quotient of the actual prolonged steps. -/
abbrev gradeRead := quotientRead S (S.prolong Q).subtype (GradedFrame.project a)
  (ModSh.Sub.inclusion a).range.mkQ_surjective

variable {M : Model (Cn k)} (F : Flag M) (g : Cn k ≃ₗ[ℂ] Cn k) {p : ℤ}
    (hi : z.val ∈ (S.chart i).U)
    (hn : ∀ v, ‖(S.chart i).meter z.val v‖ = hodgeNorm F (g v))
    (hp : ∀ v, v ∈ stepImage S i P z.val ↔ g v ∈ F.fil (p+1))

/-- The change from marked coordinates back to the Hilbert space of the
chosen centre. It is not a holomorphic orthonormal trivialization. -/
def fromMark : Cn k →ₗ[ℂ] W₀ := (chartMeter S i z).comp g.symm.toLinearMap

@[simp] theorem fromMark_apply (v : Cn k) :
    fromMark S i z g (g v) = chartMeter S i z v := by
  change chartMeter S i z (g.symm (g v)) = _
  rw [LinearEquiv.symm_apply_apply]

include hi hn in
theorem norm_fromMark (v : Cn k) : ‖fromMark S i z g v‖ = hodgeNorm F v := by
  change ‖chartMeter S i z (g.symm v)‖ = _
  rw [norm_chartMeter S i z hi,hn,LinearEquiv.apply_symm_apply]

/-- Evaluate the actual chosen readouts before specializing the atlas. -/
def latticeGram (x y : S.bundle z.val) : ℂ :=
  inner ℂ (latticeRead S z x) (latticeRead S z y)

def gradeGram {u : Z.ratPt} (hu : u.val.support ∉ D) (x y : subquotient a u) : ℂ :=
  inner ℂ (gradeRead S a ⟨u,hu⟩ x) (gradeRead S a ⟨u,hu⟩ y)

def hodgePair (x y : Cn k) : ℂ :=
  ∑ j ∈ M.steps, (sg j : ℂ) * M.h (F.Q j x) (F.Q j y)

include hi hn in
theorem latticeGram_eq (x y : S.bundle z.val) :
    latticeGram S z x y = hodgePair F (g (chartEval S i z.val x)) (g (chartEval S i z.val y)) := by
  have he (w : S.bundle z.val) : latticeRead S z w =
      fromMark S i z g (g (chartEval S i z.val w)) :=
    (lattice_chart S i z hi w).trans (fromMark_apply S i z g _).symm
  rw [latticeGram,he,he]
  exact inner_hodge F _ (norm_fromMark S i z F g hi hn) _ _

include hi hn hp in
/-- Equality of vectors, not only comparison of quotient norms. The higher
filtration step is removed by orthogonal projection, even for a non-free
presentation of the prolonged sheaf. -/
theorem gradeRead_project (w : (S.prolong Q).mod z.val)
    (hw : g (stepEval S i Q z.val w) ∈ F.fil p) :
    (gradeRead S a z (GradedFrame.project a z.val w)).val =
      fromMark S i z g (F.Q p (g (stepEval S i Q z.val w))) := by
  let R := relations S (S.prolong Q).subtype (GradedFrame.project a) z
  let v := stepEval S i Q z.val w
  let y := F.Q p (g v)
  have hy : y ∈ F.grade p := F.Q_mem _ _
  have hR : R = (stepImage S i P z.val).map (chartMeter S i z) := relations_eq S i z a hi
  have hd : v - g.symm y ∈ stepImage S i P z.val := by
    rw [hp,map_sub,LinearEquiv.apply_symm_apply]
    apply (projected_eq_iff F hw hy.1).mp
    rw [Q_on_grade F p hy,ite_eq_left rfl]
  have hq : R.mkQ (chartMeter S i z v) = Submodule.Quotient.mk (p := R) (fromMark S i z g y) := by
    apply (Submodule.Quotient.eq R).mpr
    rw [hR]
    exact ⟨_,hd,map_sub _ _ _⟩
  have ho : fromMark S i z g y ∈ Rᗮ := by
    rw [Submodule.mem_orthogonal,hR]
    rintro _ ⟨u,hu,rfl⟩
    rw [← fromMark_apply S i z g]
    exact orthogonal_grade F _ (norm_fromMark S i z F g hi hn) ((hp u).mp hu) hy
  rw [gradeRead,quotientRead_apply,lattice_chart S i z hi]
  change (R.quotientEquivOrthogonal (R.mkQ (chartMeter S i z v))).val = _
  rw [hq,Submodule.quotientEquivOrthogonal_mk R _ ho]

include hi hn hp in
/-- Check the marked coordinates only on a stalk basis. The relation-space
calculation and polarization then give the Hermitian identity on all germs. -/
theorem inner_gradeRead {l : ℕ}
    (B : Basis (Fin l) ((HolSheaf Z.ratPt) z.val) (subquotient a z.val))
    (u : Fin l → (S.prolong Q).mod z.val) (hb : ∀ j, B j = GradedFrame.project a z.val (u j))
    (hm : ∀ j, g (stepEval S i Q z.val (u j)) ∈ F.fil p)
    (A : subquotient a z.val →ₛₗ[fibreEval z.val] Cn k)
    (he : ∀ j, A (B j) = F.Q p (g (stepEval S i Q z.val (u j))))
    (x y : subquotient a z.val) :
    gradeGram S a z.property x y = (sg p : ℂ) * M.h (A x) (A y) := by
  let R := relations S (S.prolong Q).subtype (GradedFrame.project a) z
  have eq : (Rᗮ.subtype.comp (gradeRead S a z) : subquotient a z.val →ₛₗ[fibreEval z.val] W₀) =
      (fromMark S i z g).comp A := by
    apply B.ext
    intro j
    change (gradeRead S a z (B j)).val = fromMark S i z g (A (B j))
    rw [he,hb]
    exact gradeRead_project S i z a F g hi hn hp (u j) (hm j)
  have hy : A y ∈ F.grade p := by
    rw [← B.sum_repr y,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smulₛₗ,he]
    exact Submodule.smul_mem _ _ (F.Q_mem _ _)
  change inner ℂ (Rᗮ.subtype.comp (gradeRead S a z) x) (Rᗮ.subtype.comp (gradeRead S a z) y) = _
  rw [eq,LinearMap.comp_apply,LinearMap.comp_apply]
  exact inner_grade F _ (norm_fromMark S i z F g hi hn) _ hy
end Lattice

#print axioms inner_hodge
#print axioms inner_grade
#print axioms orthogonal_grade
#print axioms lattice_chart
#print axioms relations_eq
#print axioms latticeGram_eq
#print axioms gradeRead_project
#print axioms inner_gradeRead
end Deng.SatSingular.GramPolar
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent
open LocalFrames Deng.GradedFrame
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D
open Deng.BlockRead Deng.SatSingular Deng.SatSingular.GramTransition Deng.SatSingular.GramPolar
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 650000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true

/-- The canonical readout for the adjacent quotient. No reference chart
occurs in the definition, even at a point on several chart domains. -/
abbrev generalGradeRead (p : ℤ) :=
  gradeRead (𝒜) (P := r.generalFibreStep h D (p+1)) (Q := r.generalFibreStep h D p)
    (r.generalFlag_succ h D p)

/-- The Hermitian form of `generalGradeRead`, with the quotient Hilbert
space implicit. No rank bounds are needed to define it. -/
def generalGradeGram (p : ℤ) {y : D.Z.ratPt} (hy : y.val.support ∉ Δ) :
    r.generalGrade h D p y → r.generalGrade h D p y → ℂ := by
  delta generalGrade generalFlag generalWeightBundle
  exact gradeGram (𝒜) (P := r.generalFibreStep h D (p+1)) (Q := r.generalFibreStep h D p)
    (r.generalFlag_succ h D p) hy

#print axioms generalGradeGram

/-- The coordinate meter in the glued system is defined by the box meter. -/
theorem generalSystem_norm (i y : D.Z.ratPt) (v : Cn k₀) :
    let I := I₀ i
    let t := logBranch (normalAxes I.n I.C.dim) (I.t y)
    ‖((𝒜).chart i).meter y v‖ = hodgeNorm (I.m.q t) (I.m.gaugeAt t v) := by
  intro I t
  change ‖generalMeter I.m.commute I.m.character_unit (normalAxes I.n I.C.dim) I.m.q (I.t y) v‖ = _
  exact norm_generalMeter I.m.commute I.m.character_unit (normalAxes I.n I.C.dim) I.m.q (I.t y) v

#print axioms generalSystem_norm

end SelectedFrame.Restriction
end Positive.Active
end

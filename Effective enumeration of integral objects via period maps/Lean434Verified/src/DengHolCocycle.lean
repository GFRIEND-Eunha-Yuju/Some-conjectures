import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections

/-! # An actual analytic line from holomorphic change-of-frame factors

The indexing type can be large, and the cover need not be locally finite.
At a point `y` choose *any* anchor chart `a(y)` and take the germ of
`g i (a y)` at `y`, keeping `a y` fixed when taking the germ. The resulting
raw frames need not be continuous in any one trivialization. Their ratios
are exactly the specified analytic functions, as germs, not just in value.
-/
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u

structure HolCocycle (Y : Type) [TopologicalSpace Y] [Plots Y] (I : Type u) where
  domain : I → Set Y
  opened : ∀ i, IsOpen (domain i)
  cover : ∀ x, ∃ i, x ∈ domain i
  factor : I → I → Y → ℂ
  hol : ∀ i j x, x ∈ domain i → x ∈ domain j → HolAt (factor i j) x
  ne : ∀ i j x, x ∈ domain i → x ∈ domain j → factor i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    factor i j x * factor j k x = factor i k x

namespace HolCocycle
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {I : Type u} (C : HolCocycle Y I)
variable {i j k : I} {x : Y}

def anchor (x : Y) : I := (C.cover x).choose

theorem mem_anchor (x : Y) : x ∈ C.domain (C.anchor x) := (C.cover x).choose_spec

theorem germ_comp (hi : x ∈ C.domain i) (hj : x ∈ C.domain j) (hk : x ∈ C.domain k) :
    holGerm x (C.factor i j) * holGerm x (C.factor j k) = holGerm x (C.factor i k) := by
  rw [← holGerm_mul (C.hol i j x hi hj) (C.hol j k x hj hk)]
  apply holGerm_congr
  filter_upwards [(C.opened i).eventually_mem hi, (C.opened j).eventually_mem hj,
    (C.opened k).eventually_mem hk] with y hy hy' hy'' using C.cocycle i j k y hy hy' hy''

open scoped Classical in
def raw (i : I) : (HolSheaf Y).Raw := fun y =>
  if y ∈ C.domain i then holGerm y (C.factor i (C.anchor y)) else 1

theorem raw_at (hi : x ∈ C.domain i) : C.raw i x = holGerm x (C.factor i (C.anchor x)) :=
  ite_eq_left hi

theorem unit_raw (i : I) : IsUnit (C.raw i) := by
  apply Pi.isUnit_iff.mpr
  intro y
  by_cases hy : y ∈ C.domain i
  · change IsUnit (show HolOs y from C.raw i y)
    rw [C.raw_at hy, HolRing.isUnit_iff, value_holGerm (C.hol _ _ _ hy (C.mem_anchor y))]
    exact C.ne _ _ _ hy (C.mem_anchor y)
  · exact (show C.raw i y = 1 from ite_eq_right hy).symm ▸ isUnit_one

def frame (i : I) : (HolSheaf Y).Rawˣ := (C.unit_raw i).unit

theorem frame_at (hi : x ∈ C.domain i) : (C.frame i).val x = holGerm x (C.factor i (C.anchor x)) :=
  C.raw_at hi

theorem germ_ratio (hi : x ∈ C.domain i) (hj : x ∈ C.domain j) :
    holGerm x (C.factor i j) = (↑((C.frame j)⁻¹) * (C.frame i).val : (HolSheaf Y).Raw) x := by
  have h : (show (HolSheaf Y).stalk x from holGerm x (C.factor i j)) * (C.frame j).val x = (C.frame i).val x := by
    rw [C.frame_at hj, C.frame_at hi]
    exact C.germ_comp hi hj (C.mem_anchor x)
  have e : (C.frame j).val x * ((C.frame j)⁻¹).val x = 1 :=
    congrFun (Units.mul_inv (C.frame j)) x
  change _ = ((C.frame j)⁻¹).val x * (C.frame i).val x
  rw [← h, mul_comm (((C.frame j)⁻¹).val x), mul_assoc, e, mul_one]

def atlas : LineBundle.Atlas (HolSheaf Y) where
  Frame y u := ∃ i, y ∈ C.domain i ∧ C.frame i = u
  eventually := by
    rintro y u ⟨i,hy,rfl⟩
    exact ((C.opened i).eventually_mem hy).mono fun _ hz => ⟨i,hz,rfl⟩
  cover y := ⟨C.frame (C.anchor y), C.anchor y, C.mem_anchor y, rfl⟩
  compat := by
    rintro y u v ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    refine HolSheaf.regAt_iff.mpr ⟨C.factor j i, C.hol j i y hj hi, ?_⟩
    filter_upwards [(C.opened i).eventually_mem hi, (C.opened j).eventually_mem hj] with z hz hw
    exact C.germ_ratio hw hz

def line : HolLine Y := C.atlas.line

theorem regular (hi : x ∈ C.domain i) : C.line.RegAt x (C.frame i) :=
  C.atlas.regAt_line ⟨i,hi,rfl⟩

theorem value_frame (hi : x ∈ C.domain i) :
    vals (C.frame i).val x = C.factor i (C.anchor x) x := by
  change HolRing.value (show HolOs x from (C.frame i).val x) = _
  rw [C.frame_at hi]
  exact value_holGerm (C.hol _ _ _ hi (C.mem_anchor x))

theorem transition (hi : x ∈ C.domain i) (hj : x ∈ C.domain j) :
    vals (C.frame i).val x = C.factor i j x * vals (C.frame j).val x := by
  rw [C.value_frame hi, C.value_frame hj, C.cocycle _ _ _ _ hi hj (C.mem_anchor x)]

/-- A compatible positive collection of squared local lengths gives a single
squared norm in the chosen raw trivialization. Smoothness at the boundary
is deliberately not built into this construction. -/
theorem glue_metric (m : I → Y → ℝ) (pos : ∀ i y, y ∈ C.domain i → 0 < m i y)
    (glue : ∀ i j y, y ∈ C.domain i → y ∈ C.domain j →
      m i y = ‖C.factor i j y‖ ^ 2 * m j y) :
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ ∀ i y, y ∈ C.domain i →
      m i y = ‖vals (C.frame i).val y‖ ^ 2 * w y := by
  refine ⟨fun y => m (C.anchor y) y, fun y => pos _ _ (C.mem_anchor y), fun i y hy => ?_⟩
  rw [C.value_frame hy]
  exact glue _ _ _ hy (C.mem_anchor y)

#print axioms germ_comp
#print axioms germ_ratio
#print axioms regular
#print axioms transition
#print axioms glue_metric
end HolCocycle
end Positive.Active.Deng
end

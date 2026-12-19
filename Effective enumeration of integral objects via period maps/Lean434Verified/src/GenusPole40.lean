import DengExceptionalDivisor
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

/-! # A single simple pole from vanishing of algebraic H¹(𝒪)

For the canonical section `e` of a point divisor, lift a prescribed stalk
class along `𝒪(p) → 𝒪(p)/e𝒪`. Only the chosen point needs to be closed;
the Zariski space of the curve is not assumed to be T₁.
-/
noncomputable section
open AlgebraicGeometry Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000

namespace GenusPole40

section Lift
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
  {M N : ModSh.{0,0,0} R}

/-- A quotient supported at one closed point has all its stalk classes
represented by global sections of the middle term when H¹ of the kernel vanishes. -/
theorem lift_at_closed (p : X) (hp : IsClosed {p}) (j : M.Hom N)
    (hi : ∀ x, Injective (j x)) (ho : ∀ x, x ≠ p → Surjective (j x))
    (h : Subsingleton (M.H 1)) (v : N p) :
    ∃ r : N.Sections, v - r p () ∈ j.range p := by
  have seq : ModSh.ShortExact j j.range.mkQ :=
    ⟨hi, fun x => LinearMap.exact_map_mkQ_range (j x), j.range.mkQ_surjective⟩
  obtain ⟨s, hs, es⟩ := N.exists_regAt v
  have ht : j.range.quotient.sheets.Global (j.range.mkQ.rawMap s) := by
    apply Sheets.global_of_regAt
    intro x
    by_cases hx : x = p
    · subst x; exact j.range.mkQ.regAt hs
    refine (j.range.quotient.regAt_zero x).congr ?_
    filter_upwards [hp.isOpen_compl.mem_nhds (show x ∈ ({p} : Set X)ᶜ from hx)] with y hy
    exact ((Submodule.Quotient.mk_eq_zero (j.range y)).mpr (ho y hy (s y))).symm
  let q := Sheets.mkGlobal _ _ ht
  have sur : Surjective (j.range.mkQ.H 0) := Cx.surj_of_exact_zero (seq.les.right rfl) h
  obtain ⟨a, ha⟩ := sur (j.range.quotient.hZero q)
  obtain ⟨r, rfl⟩ := N.hZero.surjective a
  have he : j.range.mkQ.sections r = q :=
    j.range.quotient.hZero.injective (by rwa [← j.range.mkQ.H_hZero])
  refine ⟨r, ?_⟩
  rw [← es]
  exact (Submodule.Quotient.eq (j.range p)).mp (congrArg (fun f => f p ()) he.symm)

private def mulSection {L : LineBundle R} {e : R.Raw} (he : L.Reg e) :
    R.self.Hom L.toMod where
  stalk x := e x • (LinearMap.id : R x →ₗ[R x] R x)
  good := Sheets.map_of_regAt fun x t ht => by
    change L.RegAt x (e * t)
    rw [mul_comm]
    exact (he x).left_mul ht

end Lift

section Point
variable {X : Scheme.{0}} {p : X} {L : X.Line} {e : X.Raw}

/-- In the raw stalk framing the new section is congruent to `1` modulo
`e` at `p`; hence it is a unit there, unlike the defining section. -/
theorem section_of_cut (hp : IsClosed {p}) (hc : (boundaryIdeal {p}).IsCartier)
    (he : Cuts (boundaryIdeal {p}) L e) (h : Subsingleton (X.𝒪.toAbSh.H 1)) :
    ∃ s : X.Raw, L.Reg s ∧ e p ∣ 1 - s p ∧ IsUnit (s p) := by
  let j := mulSection he.reg
  have hi (x : X) : Injective (j x) := fun _ _ eq =>
    (mul_cancel_left_mem_nonZeroDivisors (he.regular hc x)).mp eq
  have hu (x : X) : IsUnit (e x) ↔ x ≠ p := by
    rw [he.isUnit_iff, mem_support_boundaryIdeal hp]; rfl
  have ho (x : X) (hx : x ≠ p) : Surjective (j x) := by
    intro a
    obtain ⟨z, hz⟩ : e x ∣ (show X.Os x from a) := ((hu x).mpr hx).dvd
    exact ⟨z, hz.symm⟩
  obtain ⟨r, z, hz⟩ := lift_at_closed p hp j hi ho h (1 : X.Os p)
  let s : X.Raw := fun x => r x ()
  let w : X.Os p := z
  change e p * w = 1 - s p at hz
  refine ⟨s, fun x => r.isGlobal.regAt x, ⟨w, hz.symm⟩, ?_⟩
  have heq : s p + e p * w = 1 := by rw [hz, add_comm, sub_add_cancel]
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one heq).resolve_right
    (fun hmul => (hu p).mp (isUnit_of_mul_isUnit_left hmul) rfl)

end Point

variable (Y : SchFT ℂ) [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π]

/-- The reduced closed point, not an unspecified effective thickening. -/
theorem point_cartier (dim : topologicalKrullDim Y.X = 1) (p : Y.X) (hp : IsClosed {p}) :
    (boundaryIdeal {p}).IsCartier := by
  have : Nontrivial Y.X := nontrivial_of_dim (by rw [dim]; exact zero_lt_one)
  obtain ⟨q, hq⟩ := exists_ne p
  simpa only [compl_compl] using
    (Positive.Active.Deng.ExceptionalDivisor.curve_compl_of_dense (Y := Y) dim.le
      hp.isOpen_compl (hp.isOpen_compl.dense ⟨q, hq⟩)).2

/-- The standard algebraic `𝒪(p)` has a second section, nonzero in the fibre at `p`. -/
theorem exists_section (dim : topologicalKrullDim Y.X = 1)
    (h : Subsingleton (Y.X.𝒪.toAbSh.H 1)) (p : Y.X) (hp : IsClosed {p}) :
    ∃ s : Y.X.Raw, (boundaryLine {p}).Reg s ∧ IsUnit (s p) := by
  have hc := point_cartier Y dim p hp
  obtain ⟨s, hs, _, hu⟩ := section_of_cut hp hc (cuts_boundary hc) h
  exact ⟨s, hs, hu⟩

/-- Explicit pair for the pencil construction. The first section is the canonical
one and the second can be chosen to evaluate to `1` in the raw framing. -/
theorem exists_section_ratPt (dim : topologicalKrullDim Y.X = 1)
    (h : Subsingleton (Y.X.𝒪.toAbSh.H 1)) (p : Y.ratPt) :
    let D : Set Y.X := {p.val.support}
    (boundaryLine D).Reg (boundarySection D) ∧ p.val.eval (boundarySection D) = 0 ∧
    ∃ s : Y.X.Raw, (boundaryLine D).Reg s ∧ p.val.eval s = 1 ∧
      ∀ x : Y.X, IsUnit (boundarySection D x) ∨ IsUnit (s x) := by
  let D : Set Y.X := {p.val.support}
  have hp : IsClosed D := SFT.ratPt_closed p
  have hc := point_cartier Y dim p.val.support hp
  have he : p.val.eval (boundarySection D) = 0 := by
    by_contra hn
    exact (isUnit_boundarySection hp hc).mp ((p.val.eval_ne_zero_iff _).mp hn) rfl
  obtain ⟨s, hs, ⟨z, hz⟩, hu⟩ := section_of_cut hp hc (cuts_boundary hc) h
  refine ⟨(cuts_boundary hc).reg, he, s, hs, ?_, ?_⟩
  · have eq := congrArg p.val.evalOs hz
    rw [map_sub, map_one, map_mul] at eq
    change 1 - p.val.eval s = p.val.eval (boundarySection D) * p.val.evalOs z at eq
    rw [he, zero_mul, sub_eq_zero] at eq
    exact eq.symm
  · intro x
    by_cases hx : x = p.val.support
    · subst x; exact Or.inr hu
    · exact Or.inl ((isUnit_boundarySection hp hc).mpr hx)

end GenusPole40

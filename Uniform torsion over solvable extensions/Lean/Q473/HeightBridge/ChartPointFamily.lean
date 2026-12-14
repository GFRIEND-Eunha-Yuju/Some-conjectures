import Q473.HeightBridge.ChartAlgebra
import Q473.HeightBridge.ProjectivePoints
import Q473.HeightBridge.ChartDomain

/-!
# From rational points of Proj to projective coordinate vectors

Choose a chart through each point, using the designated chart whenever
possible. The local coordinate sections give a nonzero vector. Two
proportional vectors give the same scheme morphism on the intersection
of their two charts. This proves injectivity for a family of distinct
rational points.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial

namespace Q473.Height

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

variable {k D P : Type} [Field k]

theorem projectiveCoords_vanish (I : Ideal (MvPolynomial D k)) (i₀ : D)
    (ι : P → Projectivization k (D → k))
    (hv : ∀ p (c : k) w, w ∈ I → eval (c • (ι p).rep) w = 0)
    (p : P) (w : MvPolynomial D k) (hw : w ∈ I) :
    eval (projectiveCoords i₀ (ι p)) w = 0 := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _
    (projectiveCoords_ne_zero i₀ (ι p)) (ι p).rep_ne_zero).mp
      ((mk_projectiveCoords i₀ (ι p)).trans (ι p).mk_rep.symm)
  rw [← ha]
  exact hv p a w hw

variable (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    (rational : P → (Spec (CommRingCat.of k) ⟶ Proj (quotientPieces I)))

/-- The factorization through one coordinate chart determines the
scheme point. The witness chart is allowed to vary with the point. -/
def CoordinatePointFactor (x : D → k) (hv : ∀ w ∈ I, eval x w = 0)
    (p : P) (i : D) : Prop :=
  ∃ hi : eval x (X i) ≠ 0, rational p =
    Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) (X i)
      (quotientPointLift I x hv (X i) hi)) ≫
      Proj.awayι (quotientPieces I) _
        (quotientPieces_mem I (isHomogeneous_X k i)) one_pos

theorem eq_of_coordinatePointFactor {x : D → k} {hv : ∀ w ∈ I, eval x w = 0}
    {p q : P} {i j : D} (hp : CoordinatePointFactor I rational x hv p i)
    (hq : CoordinatePointFactor I rational x hv q j) : rational p = rational q := by
  obtain ⟨hi, hpi⟩ := hp
  obtain ⟨hj, hqj⟩ := hq
  exact hpi.trans ((quotient_chart_overlap I x hv (X i) (X j)
    (isHomogeneous_X k i) one_pos (isHomogeneous_X k j) one_pos hi hj).trans hqj.symm)

set_option maxHeartbeats 1000000 in
theorem projective_point_family (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (hinj : Function.Injective rational) (i₀ : D)
    (cover : ∀ p, ∃ i, SchemePoints.point rational p ∈ coordinateOpen I i)
    [∀ i, Algebra k Γ(Proj (quotientPieces I), coordinateOpen I i)]
    (g : ∀ i, D → Γ(Proj (quotientPieces I), coordinateOpen I i))
    (hfixed : ∀ i p hp (c : k), SchemePoints.spec rational (coordinateOpen I i) p hp
      (algebraMap k _ c) = c)
    (hc : ∀ i (c : k), coordinateSection I i (algebraMap k _ c) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (C c)))
    (hr : ∀ i j, coordinateSection I i (g i j) *
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X i)) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (X j))) :
    ∃ ι : P → Projectivization k (D → k), Function.Injective ι ∧
      ∃ hv : ∀ p (c : k) w, w ∈ I → eval (c • (ι p).rep) w = 0,
        (∀ p, ∃ i, CoordinatePointFactor I rational (projectiveCoords i₀ (ι p))
          (projectiveCoords_vanish I i₀ ι hv p) p i) ∧
        ∀ p hp, ∃ h : (fun j => SchemePoints.spec rational (coordinateOpen I i₀)
          p hp (g i₀ j)) ≠ 0, Projectivization.mk k _ h = ι p := by
  classical
  have selectChart (p : P) : ∃ i, SchemePoints.point rational p ∈ coordinateOpen I i ∧
      (SchemePoints.point rational p ∈ coordinateOpen I i₀ → i = i₀) := by
    by_cases hp : SchemePoints.point rational p ∈ coordinateOpen I i₀
    · exact ⟨i₀, hp, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := cover p
      exact ⟨i, hi, fun h => (hp h).elim⟩
  choose index mem prefer using selectChart
  let value (p : P) (i : D) (hp : SchemePoints.point rational p ∈ coordinateOpen I i) :=
    fun j => SchemePoints.spec rational (coordinateOpen I i) p hp (g i j)
  let y (p : P) := value p (index p) (mem p)
  have hone (p : P) : y p (index p) = 1 := by
    unfold y value
    rw [coordinate_self I (index p) (g _) (hr _), map_one]
  have hne (p : P) : y p ≠ 0 := by
    intro h
    exact zero_ne_one ((congrFun h (index p)).symm.trans (hone p))
  let ι (p : P) := Projectivization.mk k (y p) (hne p)
  have hv : ∀ p (c : k) w, w ∈ I → eval (c • (ι p).rep) w = 0 := by
    intro p c w hw
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _
      (ι p).rep_ne_zero (hne p)).mp (ι p).mk_rep
    rw [← ha, smul_smul]
    exact coordinate_point_vanish I (index p) (g _) (hc _) (hr _) hI
      (SchemePoints.spec rational _ p (mem p)) (hfixed _ p (mem p)) _ w hw
  have factor (p q : P) (he : ι p = ι q) :
      CoordinatePointFactor I rational (projectiveCoords i₀ (ι q))
        (projectiveCoords_vanish I i₀ ι hv q) p (index p) := by
    let x := projectiveCoords i₀ (ι q)
    have hrat (j : D) : x j / x (index p) = y p j := by
      have h := projectiveCoords_ratio_of_mk i₀ (ι q) (y p) (hne p) he j (index p)
      rw [hone, div_one] at h
      exact h
    have hxi : x (index p) ≠ 0 := by
      intro h
      have ht := hrat (index p)
      rw [h, div_zero, hone] at ht
      exact zero_ne_one ht
    refine ⟨by simpa only [eval_X] using hxi, ?_⟩
    exact quotient_point_of_coordinates I x (projectiveCoords_vanish I i₀ ι hv q)
      rational p (index p) hxi (mem p) (g _)
      (coordinate_generators I (index p) (g _) (hc _) (hr _))
      (fun j => (hrat j).symm) (hfixed _ p (mem p)) (hc _) (hr _)
  refine ⟨ι, ?_, hv, fun p => ⟨index p, factor p p rfl⟩, ?_⟩
  · intro p q he
    exact hinj (eq_of_coordinatePointFactor I rational (factor p q he) (factor q q rfl))
  · intro p hp
    have heq (i : D) (hi : SchemePoints.point rational p ∈ coordinateOpen I i)
        (h : i = i₀) : value p i hi = value p i₀ hp := by subst i; rfl
    have he : y p = value p i₀ hp := heq _ (mem p) (prefer p hp)
    change ∃ h : value p i₀ hp ≠ 0, Projectivization.mk k _ h = ι p
    rw [← he]
    exact ⟨hne p, rfl⟩

end Q473.Height

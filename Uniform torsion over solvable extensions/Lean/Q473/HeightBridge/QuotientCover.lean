import Q473.HeightBridge.QuotientGrading
import Q473.HeightBridge.ProjectiveCover
import Q473.HeightBridge.ChartCoordinates

/-! # Basic open covers of the homogeneous coordinate ring -/

open AlgebraicGeometry MvPolynomial DirectSum

namespace Q473.Height

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A D k : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)]

/-- Projection to each degree commutes with reduction modulo the equations. -/
theorem quotient_proj_mk (n : ℕ) (f : MvPolynomial D k) :
    GradedRing.proj (quotientPieces I) n (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I (GradedRing.proj (homogeneousSubmodule D k) n f) := by
  induction f using Decomposition.inductionOn (homogeneousSubmodule D k) with
  | zero => simp only [map_zero]
  | @homogeneous i f =>
    have hf : Ideal.Quotient.mk I f.val ∈ quotientPieces I i :=
      quotientPieces_mem I f.property
    rw [GradedRing.proj_apply, GradedRing.proj_apply]
    by_cases hi : i = n
    · subst i
      rw [decompose_of_mem_same _ hf, decompose_of_mem_same _ f.property]
    · rw [decompose_of_mem_ne _ hf hi, decompose_of_mem_ne _ f.property hi, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- A homogeneous prime containing the equations gives a projective
point of the quotient. The degree-zero projection detects irrelevance. -/
theorem quotient_projective_point
    (p : ProjectiveSpectrum (homogeneousSubmodule D k))
    (hIp : I ≤ p.asHomogeneousIdeal.toIdeal) :
    ∃ y : Proj (quotientPieces I), ∀ f : MvPolynomial D k,
      y ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I f) ↔
        p ∈ ProjectiveSpectrum.basicOpen (homogeneousSubmodule D k) f := by
  let J := Ideal.map (Ideal.Quotient.mk I) p.asHomogeneousIdeal.toIdeal
  have surj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have pull (f : MvPolynomial D k) :
      Ideal.Quotient.mk I f ∈ J ↔ f ∈ p.asHomogeneousIdeal.toIdeal := by
    constructor
    · intro hf
      obtain ⟨g, hg, he⟩ := (Ideal.mem_map_iff_of_surjective _ surj).mp hf
      have hdiff : f - g ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, he, sub_self]
      simpa only [sub_add_cancel] using p.asHomogeneousIdeal.toIdeal.add_mem (hIp hdiff) hg
    · exact fun hf => Ideal.mem_map_of_mem _ hf
  have hprime : J.IsPrime :=
    Ideal.map_isPrime_of_surjective surj
      (fun _ hf => hIp (Ideal.Quotient.eq_zero_iff_mem.mp hf))
  have hhom : J.IsHomogeneous (quotientPieces I) := by
    intro n z hz
    obtain ⟨f, rfl⟩ := surj z
    change GradedRing.proj (quotientPieces I) n (Ideal.Quotient.mk I f) ∈ J
    rw [quotient_proj_mk, pull]
    exact p.asHomogeneousIdeal.isHomogeneous n ((pull f).mp hz)
  have hirr : ¬ (HomogeneousIdeal.irrelevant (quotientPieces I)).toIdeal ≤ J := by
    intro h
    apply p.not_irrelevant_le
    intro f hf
    apply (pull f).mp
    apply h
    apply (HomogeneousIdeal.mem_irrelevant_iff (quotientPieces I) _).mpr
    rw [quotient_proj_mk, (HomogeneousIdeal.mem_irrelevant_iff
      (homogeneousSubmodule D k) f).mp hf, map_zero]
  let y : ProjectiveSpectrum (quotientPieces I) := ⟨⟨J, hhom⟩, hprime, hirr⟩
  refine ⟨y, fun f => ?_⟩
  exact not_congr (pull f)

/-- Pull the actual scheme cover back to the closed projective locus. -/
theorem projective_cover_of_quotient_cover (Q : A → MvPolynomial D k)
    (hcover : ∀ y : Proj (quotientPieces I), ∃ a,
      y ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))) :
    ∀ p : ProjectiveSpectrum (homogeneousSubmodule D k), I ≤ p.asHomogeneousIdeal.toIdeal →
      ∃ a, p ∈ ProjectiveSpectrum.basicOpen (homogeneousSubmodule D k) (Q a) := by
  intro p hIp
  obtain ⟨y, hy⟩ := quotient_projective_point I p hIp
  obtain ⟨a, ha⟩ := hcover y
  exact ⟨a, (hy (Q a)).mp ha⟩

theorem coordinate_radical_of_quotient_cover (Q : A → MvPolynomial D k)
    (hI : I.IsHomogeneous (homogeneousSubmodule D k))
    (hQ : ∀ a, ∃ d, (Q a).IsHomogeneous d)
    (hcover : ∀ y : Proj (quotientPieces I), ∃ a,
      y ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (Q a))) :
    ∀ i, X i ∈ (I ⊔ Ideal.span (Set.range Q)).radical :=
  coordinate_radical_of_projective_cover I Q hI hQ
    (projective_cover_of_quotient_cover I Q hcover)

/-- The classes of the variables generate the quotient over degree zero. -/
theorem coordinateOpen_cover :
    (⨆ i, coordinateOpen I i) = ⊤ := by
  let coords : D → MvPolynomial D k ⧸ I :=
    fun i => Ideal.Quotient.mkₐ k I (X i)
  apply Proj.iSup_basicOpen_eq_top' (quotientPieces I) coords
  · exact fun i => ⟨1, quotientPieces_mem I (isHomogeneous_X k i)⟩
  · apply top_unique
    intro z hz
    clear hz
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I z
    induction P using MvPolynomial.induction_on with
    | C c =>
      let w : ↥(quotientPieces I 0) :=
        ⟨Ideal.Quotient.mkₐ k I (C c), quotientPieces_mem I (isHomogeneous_C (σ := D) c)⟩
      exact (Algebra.adjoin (↥(quotientPieces I 0)) (Set.range coords)).algebraMap_mem w
    | add P R ihP ihR =>
      rw [map_add]
      exact add_mem ihP ihR
    | mul_X P i ih =>
      rw [map_mul]
      exact mul_mem ih (Algebra.subset_adjoin (show coords i ∈ Set.range coords from ⟨i, rfl⟩))

theorem exists_coordinateOpen (p : Proj (quotientPieces I)) :
    ∃ i, p ∈ coordinateOpen I i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [coordinateOpen_cover]
  trivial

/-- Refine an open neighborhood by a positive-degree homogeneous polynomial.
Taking a single degree component preserves membership, and multiplication
by a coordinate nonvanishing at p gives positive degree. -/
theorem exists_quotient_basicOpen (U : (Proj (quotientPieces I)).Opens)
    (p : Proj (quotientPieces I)) (hp : p ∈ U) :
    ∃ (Q : MvPolynomial D k) (d : ℕ), Q.IsHomogeneous d ∧ 0 < d ∧
      p ∈ Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q) ∧
      Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I Q) ≤ U := by
  obtain ⟨V, ⟨z, rfl⟩, hpz, hzU⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens (quotientPieces I)).exists_subset_of_mem_open
      hp U.isOpen
  have hz : p ∈ Proj.basicOpen (quotientPieces I) z := hpz
  rw [Proj.basicOpen_eq_iSup_proj] at hz
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  have hpiece : GradedRing.proj (quotientPieces I) d z ∈ quotientPieces I d :=
    (decompose (quotientPieces I) z d).property
  obtain ⟨R, hR, he⟩ := Submodule.mem_map.mp hpiece
  change Ideal.Quotient.mkₐ k I R = GradedRing.proj (quotientPieces I) d z at he
  obtain ⟨i, hi⟩ := exists_coordinateOpen I p
  refine ⟨R * X i, d + 1, MvPolynomial.IsHomogeneous.mul hR (isHomogeneous_X k i),
    Nat.succ_pos d, ?_, ?_⟩
  · rw [map_mul, Proj.basicOpen_mul, he]
    exact ⟨hd, hi⟩
  · rw [map_mul, Proj.basicOpen_mul, he]
    apply le_trans inf_le_left
    have hzle : Proj.basicOpen (quotientPieces I) z ≤ U := hzU
    rw [Proj.basicOpen_eq_iSup_proj] at hzle
    exact le_trans (le_iSup (fun i : ℕ =>
      Proj.basicOpen (quotientPieces I) (GradedRing.proj (quotientPieces I) i z)) d) hzle

end Q473.Height

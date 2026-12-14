import Q473.HeightBridge.ChartOverlap

/-!
# Recognizing the morphism of a rational point from affine coordinates

A point of an affine open is determined by evaluation on algebra
generators. One chart then suffices to determine the point in any
other standard open on which its coordinates are defined.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in
/-- Converse to the compatibility of stalk evaluation with an affine chart. -/
theorem point_of_chart_germ {X : Scheme} {A B : CommRingCat} [IsLocalRing B]
    (U : X.Opens) (e : U.toScheme ≅ Spec A) (b : A ≅ Γ(X, U))
    (he : e.hom = U.toSpecΓ ≫ Spec.map b.hom)
    (r : Spec B ⟶ X) (ρ : A ⟶ B) (hp : r (IsLocalRing.closedPoint B) ∈ U)
    (hs : X.presheaf.germ U _ hp ≫ Scheme.stalkClosedPointTo r = b.inv ≫ ρ) :
    r = Spec.map ρ ≫ e.inv ≫ U.ι := by
  have hfactor : Spec.map (Scheme.stalkClosedPointTo r) ≫
      U.fromSpecStalkOfMem _ hp = Spec.map ρ ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
      he, U.fromSpecStalkOfMem_toSpecΓ_assoc, ← Category.assoc, ← Spec.map_comp,
      hs, ← Spec.map_comp, ← Category.assoc, b.hom_inv_id, Category.id_comp]
  rw [← Category.assoc, ← hfactor, Category.assoc, U.fromSpecStalkOfMem_ι,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

private theorem equal_on_chart_generators {k R D : Type}
    [Field k] [CommRing R] [Algebra k R] (g : D → R)
    (hgen : Algebra.adjoin k (Set.range g) = ⊤) (u v : R →+* k)
    (hs : ∀ c : k, u (algebraMap k R c) = v (algebraMap k R c))
    (hg : ∀ j, u (g j) = v (g j)) : u = v := by
  apply RingHom.ext
  intro z
  have hz : z ∈ Algebra.adjoin k (Set.range g) := by rw [hgen]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    exact hg j
  | algebraMap c => exact hs c
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

variable {k D P : Type} [Field k]

/-- The open where the i-th projective coordinate is nonzero. -/
abbrev coordinateOpen (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    (i : D) : (Proj (quotientPieces I)).Opens :=
  Proj.basicOpen (quotientPieces I) (Ideal.Quotient.mkₐ k I (MvPolynomial.X i))

/-- A coordinate-chart section viewed inside the full localization. -/
abbrev coordinateSection (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    (i : D) (s : Γ(Proj (quotientPieces I), coordinateOpen I i)) :=
  gradedSectionValue (quotientPieces I) (Ideal.Quotient.mkₐ k I)
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos s

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Pointwise agreement on constants and the coordinate ratios determines
the chart factorization. The identities for sections are independent of p. -/
theorem quotient_point_of_coordinates (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)] (x : D → k)
    (vanish : ∀ g ∈ I, MvPolynomial.eval x g = 0)
    (rational : P → (Spec (CommRingCat.of k) ⟶ Proj (quotientPieces I)))
    (p : P) (i : D) (hi : x i ≠ 0)
    (hp : SchemePoints.point rational p ∈ coordinateOpen I i)
    [Algebra k Γ(Proj (quotientPieces I), coordinateOpen I i)]
    (g : D → Γ(Proj (quotientPieces I), coordinateOpen I i))
    (hgen : Algebra.adjoin k (Set.range g) = ⊤)
    (hchart : ∀ j, SchemePoints.spec rational (coordinateOpen I i) p hp (g j) = x j / x i)
    (hfixed : ∀ c : k, SchemePoints.spec rational (coordinateOpen I i) p hp
      (algebraMap k _ c) = c)
    (hscalar : ∀ c : k, coordinateSection I i (algebraMap k _ c) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (MvPolynomial.C c)))
    (hratio : ∀ j, coordinateSection I i (g j) *
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (MvPolynomial.X i)) =
      algebraMap (MvPolynomial D k ⧸ I) _ (Ideal.Quotient.mkₐ k I (MvPolynomial.X j))) :
    rational p =
      Spec.map (gradedChartHom (quotientPieces I) (Ideal.Quotient.mkₐ k I) (MvPolynomial.X i)
        (quotientPointLift I x vanish (MvPolynomial.X i) (by simpa using hi))) ≫
      Proj.awayι (quotientPieces I) _
        (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos := by
  let q := Ideal.Quotient.mkₐ k I
  let U := coordinateOpen I i
  have hxi : MvPolynomial.eval x (MvPolynomial.X i) ≠ 0 := by simpa using hi
  let eval := quotientPointLift I x vanish (MvPolynomial.X i) hxi
  let ρ := gradedChartHom (quotientPieces I) q (MvPolynomial.X i) eval
  let b := Proj.basicOpenIsoAway (quotientPieces I) _
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos
  let e := Proj.basicOpenIsoSpec (quotientPieces I) _
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos
  refine point_of_chart_germ U e b rfl (rational p) ρ hp ?_
  have hev (N : MvPolynomial D k) :
      eval (algebraMap (MvPolynomial D k ⧸ I) _ (q N)) = MvPolynomial.eval x N :=
    quotientPointLift_eval I x vanish _ hxi N
  have hhom : SchemePoints.spec rational U p hp = (b.inv ≫ ρ).hom := by
    apply equal_on_chart_generators g hgen
    · intro c
      change SchemePoints.spec rational U p hp (algebraMap k _ c) =
        eval (coordinateSection I i (algebraMap k _ c))
      rw [hfixed, hscalar, hev, MvPolynomial.eval_C]
    · intro j
      change SchemePoints.spec rational U p hp (g j) = eval (coordinateSection I i (g j))
      rw [hchart, div_eq_iff hi]
      have h := congrArg eval (hratio j)
      rw [map_mul, hev, hev, MvPolynomial.eval_X, MvPolynomial.eval_X] at h
      exact h.symm
  apply CommRingCat.hom_ext
  exact hhom

end Q473.Height

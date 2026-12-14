import Q473.DepthBridge.PullbackModel
import Q473.CountBridge.BaseRank

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.DepthBridge
open Q473.Variety Q473.CountBridge

universe u

/-- Incomparability preserves strict prime chains under contraction.
Surjectivity lifts the first prime, and going up lifts the rest. -/
private theorem dim_eq_integral_ring {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hi : f.IsIntegral) (hs : Function.Surjective (PrimeSpectrum.comap f)) :
    ringKrullDim S = ringKrullDim R := by
  let := f.toAlgebra
  let : Algebra.IsIntegral R S := ⟨hi⟩
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) ?_
    intro P Q h
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) h
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    obtain ⟨P, hP⟩ := hs l.head
    let : P.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
    obtain ⟨L, hL, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    exact le_iSup_of_le L (by rw [hL])

private theorem dim_eq_integral_affine {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [IsIntegralHom f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let : IsAffine X := isAffine_of_isAffineHom f
  have hs : Surjective (Spec.map f.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff @Surjective (arrowIsoSpecΓOfIsAffine f)).mp
      inferInstance
  rw [dim_eq_affine_ring X, dim_eq_affine_ring Y]
  exact dim_eq_integral_ring f.appTop.hom (f.isIntegral_app ⊤ (isAffineOpen_top Y)) hs.surj

/-- An integral surjection preserves every finite upper bound on dimension. -/
theorem dim_le_iff_of_integral_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIntegralHom f] [Surjective f] (d : ℕ) :
    topologicalKrullDim X ≤ d ↔ topologicalKrullDim Y ≤ d := by
  have chart (U : Y.Opens) (hU : IsAffineOpen U) :
      topologicalKrullDim ↥(f ⁻¹ᵁ U) = topologicalKrullDim ↥U := by
    let : IsAffine U.toScheme := hU
    let : Surjective (f ∣_ U) :=
      MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict f U).flip
        inferInstance
    exact dim_eq_integral_affine (f ∣_ U)
  constructor
  · intro h
    apply dim_le_of_open_charts
    intro y
    obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ (⊤ : Y.Opens) from Set.mem_univ y)
    refine ⟨↥U, inferInstance, Subtype.val, U.2.isOpenEmbedding_subtypeVal, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    rw [← chart U hU]
    exact (topologicalKrullDim_subspace_le X (f ⁻¹ᵁ U)).trans h
  · intro h
    apply dim_le_of_open_charts
    intro x
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f x ∈ (⊤ : Y.Opens) from Set.mem_univ _)
    refine ⟨↥(f ⁻¹ᵁ U), inferInstance, Subtype.val, (f ⁻¹ᵁ U).2.isOpenEmbedding_subtypeVal,
      ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rw [chart U hU]
    exact (topologicalKrullDim_subspace_le Y U).trans h

/-- Base change along an integral surjection of field spectra preserves dimension. -/
theorem exists_integral_pullback {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (f : Spec (.of L) ⟶ Spec (.of K))
    [IsIntegralHom f] [Surjective f] :
    ∃ P : PullbackModel A f, P.variety.dim = A.dim := by
  let : Smooth A.obj.hom := A.smooth
  let : IsProper A.obj.hom := A.proper
  let : GeometricallyConnected A.obj.hom := A.connected
  let X := (Over.pullback f).obj A.obj
  have hs : Smooth X.hom := by change Smooth (pullback.snd A.obj.hom f); infer_instance
  have hp : IsProper X.hom := by change IsProper (pullback.snd A.obj.hom f); infer_instance
  have hc : GeometricallyConnected X.hom := by
    change GeometricallyConnected (pullback.snd A.obj.hom f)
    infer_instance
  have hd : topologicalKrullDim X.left = A.dim := by
    have bounds (d : ℕ) : topologicalKrullDim X.left ≤ d ↔ topologicalKrullDim A.obj.left ≤ d :=
      dim_le_iff_of_integral_surjective (pullback.fst A.obj.hom f) d
    have upper := (bounds A.dim).mpr A.dim_eq.le
    let o := (overChange A f (Over.mk (𝟙 (Spec (.of L))))).symm 0
    let x : X.left := o.left (show PrimeSpectrum L from ⟨⊥, inferInstance⟩)
    obtain ⟨n, hn⟩ := scheme_dim_nat_of_bound x upper
    exact le_antisymm upper (A.dim_eq.ge.trans (((bounds n).mp hn.le).trans hn.ge))
  let B : AbelianVariety L := {
    obj := X
    smooth := hs
    proper := hp
    connected := hc
    dim := A.dim
    dim_eq := hd
    groupLaw := fun T => (overChange A f T).addCommGroup
    natural := by
      intro S T v y z
      let := (overChange A f T).addCommGroup
      let := (overChange A f S).addCommGroup
      apply (overChange A f S).injective
      have add (R : Over (Spec (.of L))) (a b : R ⟶ (Over.pullback f).obj A.obj) :
          letI := (overChange A f R).addCommGroup
          overChange A f R (a+b) = overChange A f R a + overChange A f R b := by
        let := (overChange A f R).addCommGroup
        exact (overChange A f R).addEquiv.map_add a b
      rw [add, overChange_natural, add, overChange_natural, overChange_natural, map_add]
  }
  exact ⟨⟨B, fun T => (overChange A f T).addEquiv,
    fun u y => overChange_natural A f u y⟩, rfl⟩

/-- The pullback to the chosen algebraic closure has the original dimension. -/
theorem exists_geometric_pullback {K : Type} [Field K] (A : AbelianVariety K) :
    ∃ P : PullbackModel A (geometricSpec K).hom, P.variety.dim = A.dim := by
  have hi : IsIntegralHom (geometricSpec K).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap K (AlgebraicClosure K)).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hs : Surjective (geometricSpec K).hom := by
    refine ⟨fun y => ⟨(show PrimeSpectrum (AlgebraicClosure K) from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum K) _ _
  exact @exists_integral_pullback K (AlgebraicClosure K) _ _ A (geometricSpec K).hom hi hs

end Q473.DepthBridge

import BatchEnumeration

/-!
# Geometric atlas points and the dimension of the coordinate ring

The scalar equation in `FiniteAtlas` says exactly that the ring map associated
with a point fixes `qbar`. We count these maps on the whole geometric atlas.
For a finite type algebra, kernels identify the points with the maximal
spectrum. The Jacobson property then detects dimension at most zero.
-/
open AlgebraicGeometry CategoryTheory Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace Positive.Output.FiniteAtlas
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000

variable (U : Type) [CommRing U]

/-- The actual points over the identity used in `Positive.Output.FiniteAtlas`. -/
abbrev Point := {z : Sp qbar ⟶ Sp (qbar ⊗[ℤ] U) // z ≫ scalarProjection U = 𝟙 _}

/-- The affine correspondence restricted to morphisms over `Spec qbar`. -/
def pointEquiv : Point U ≃ ((qbar ⊗[ℤ] U) →ₐ[qbar] qbar) where
  toFun z := { Sp.pre z.val with
    commutes' := by
      have h : (Sp.pre z.val).comp (algebraMap qbar (qbar ⊗[ℤ] U)) = RingHom.id qbar := by
        apply ZeroJoin.ring_ext
        change Sp.map ((Sp.pre z.val).comp (algebraMap qbar (qbar ⊗[ℤ] U))) =
          Sp.map (RingHom.id qbar)
        rw [Sp.map_comp, Sp.map_pre, Sp.map_id]
        exact z.property
      exact fun a => DFunLike.congr_fun h a }
  invFun f := ⟨Sp.map f.toRingHom, by
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap qbar (qbar ⊗[ℤ] U)) = 𝟙 _
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext fun a => f.commutes a)⟩
  left_inv z := Subtype.ext (Sp.map_pre z.val)
  right_inv f := AlgHom.ext fun a => DFunLike.congr_fun (Sp.pre_map f.toRingHom) a

theorem iff_finite_algHom : FiniteAtlas U ↔ Finite ((qbar ⊗[ℤ] U) →ₐ[qbar] qbar) :=
  Set.finite_coe_iff.symm.trans (pointEquiv U).finite_iff

/-- Restricting along the right tensor factor recovers the map on the input ring. -/
def pointEquivRingHom : Point U ≃ (U →+* qbar) :=
  (pointEquiv U).trans ((Algebra.TensorProduct.liftEquivRight ℤ qbar U qbar).symm.trans
    (RingHom.equivIntAlgHom U qbar).symm)

theorem iff_finite_ringHom : FiniteAtlas U ↔ Finite (U →+* qbar) :=
  Set.finite_coe_iff.symm.trans (pointEquivRingHom U).finite_iff

/-- Finite-dimensional geometric coordinate rings may have nilpotents. -/
theorem of_finiteDimensional [FiniteDimensional qbar (qbar ⊗[ℤ] U)] : FiniteAtlas U :=
  (iff_finite_algHom U).mpr inferInstance

/-- The dimension bounds the number of distinct points, even for nonreduced algebras. -/
theorem card_le_finrank [FiniteDimensional qbar (qbar ⊗[ℤ] U)] :
    Nat.card (Point U) ≤ Module.finrank qbar (qbar ⊗[ℤ] U) := by
  rw [Nat.card_congr (pointEquiv U)]
  exact card_algHom_le_finrank qbar (qbar ⊗[ℤ] U) qbar

section Kernels
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

/-- A rational point determines a maximal ideal since its values contain all scalars. -/
def kernelPoint (f : R →ₐ[F] F) : MaximalSpectrum R :=
  ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f
    (fun a => ⟨algebraMap F R a, f.commutes a⟩)⟩

theorem kernelPoint_injective : Function.Injective (kernelPoint (F := F) (R := R)) := by
  intro f g h
  have he : RingHom.ker f = RingHom.ker g := congrArg MaximalSpectrum.asIdeal h
  apply AlgHom.ext
  intro x
  have hx : x - algebraMap F R (f x) ∈ RingHom.ker g := by
    rw [← he, RingHom.mem_ker, map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [RingHom.mem_ker, map_sub, g.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hx
  exact hx.symm

/-- A finite type residue field over an algebraically closed field embeds back into it. -/
theorem kernelPoint_surjective [IsAlgClosed F] [Algebra.FiniteType F R] :
    Function.Surjective (kernelPoint (F := F) (R := R)) := by
  intro m
  let : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m.asIdeal)
  let g : (R ⧸ m.asIdeal) →ₐ[F] F := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ F m.asIdeal), MaximalSpectrum.ext ?_⟩
  change RingHom.ker (g.comp (Ideal.Quotient.mkₐ F m.asIdeal)) = m.asIdeal
  ext x
  rw [RingHom.mem_ker, AlgHom.comp_apply]
  change g (Ideal.Quotient.mk m.asIdeal x) = 0 ↔ _
  rw [map_eq_zero_iff g g.injective, Ideal.Quotient.eq_zero_iff_mem]
end Kernels

/-- Even without finite generation, finitely many maximal ideals suffice. -/
theorem of_finite_maximalSpectrum [Finite (MaximalSpectrum (qbar ⊗[ℤ] U))] : FiniteAtlas U :=
  (iff_finite_algHom U).mpr (Finite.of_injective _ kernelPoint_injective)

theorem of_isArtinianRing [IsArtinianRing (qbar ⊗[ℤ] U)] : FiniteAtlas U :=
  of_finite_maximalSpectrum U

theorem of_krullDimLE_zero [IsNoetherianRing (qbar ⊗[ℤ] U)]
    [Ring.KrullDimLE 0 (qbar ⊗[ℤ] U)] : FiniteAtlas U := by
  have : IsArtinianRing (qbar ⊗[ℤ] U) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact of_isArtinianRing U

/-- In a Jacobson spectrum the closed points are dense. If finite, they exhaust it. -/
theorem krullDimLE_zero_of_finite_maximalSpectrum {R : Type} [CommRing R]
    [IsJacobsonRing R] [Finite (MaximalSpectrum R)] : Ring.KrullDimLE 0 R := by
  have hclosed : (closedPoints (PrimeSpectrum R)).Finite := by
    refine (Set.finite_range (MaximalSpectrum.toPrimeSpectrum (R := R))).subset ?_
    intro p hp
    exact ⟨⟨p.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp⟩, rfl⟩
  exact (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp
    (JacobsonSpace.discreteTopology hclosed)).2

section FiniteType
variable [Algebra.FiniteType qbar (qbar ⊗[ℤ] U)]

/-- The geometric atlas points correspond to all maximal ideals, via their kernels. -/
def pointEquivMaximalSpectrum : Point U ≃ MaximalSpectrum (qbar ⊗[ℤ] U) :=
  (pointEquiv U).trans (Equiv.ofBijective kernelPoint
    ⟨kernelPoint_injective, kernelPoint_surjective⟩)

theorem iff_finite_maximalSpectrum : FiniteAtlas U ↔ Finite (MaximalSpectrum (qbar ⊗[ℤ] U)) :=
  Set.finite_coe_iff.symm.trans (pointEquivMaximalSpectrum U).finite_iff

theorem iff_krullDimLE_zero : FiniteAtlas U ↔ Ring.KrullDimLE 0 (qbar ⊗[ℤ] U) := by
  constructor
  · intro h
    have := (iff_finite_maximalSpectrum U).mp h
    have : IsJacobsonRing (qbar ⊗[ℤ] U) := isJacobsonRing_of_finiteType (A := qbar)
    exact krullDimLE_zero_of_finite_maximalSpectrum
  · intro h
    have := Algebra.FiniteType.isNoetherianRing qbar (qbar ⊗[ℤ] U)
    exact of_krullDimLE_zero U

theorem iff_finiteDimensional : FiniteAtlas U ↔ FiniteDimensional qbar (qbar ⊗[ℤ] U) :=
  (iff_krullDimLE_zero U).trans (Module.finite_iff_krullDimLE_zero qbar (qbar ⊗[ℤ] U)).symm

theorem iff_isArtinianRing : FiniteAtlas U ↔ IsArtinianRing (qbar ⊗[ℤ] U) :=
  (iff_finiteDimensional U).trans (Module.finite_iff_isArtinianRing qbar (qbar ⊗[ℤ] U))
end FiniteType

section Chart
variable {U} {S : Scheme.{0}} {D : Atlas S} {A B : Type} [CommRing A] [CommRing B]
  [Algebra U A] {d w k : ℕ}

/-- The chart coordinates identify the points used by the enumeration with `Point U`. -/
def chartPointEquiv (T : Chart D U A B d w k) :
    (Spec (CommRingCat.of qbar) ⟶ D.U) ≃ Point U := by
  refine (Equiv.ofBijective (coord (M := qbar) T.u) ⟨coord_inj T.u, ?_⟩).trans
    (pointEquivRingHom U).symm
  intro f
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ T.u.inv, ?_⟩
  apply ZeroJoin.ring_ext
  rw [coord_spec, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem iff_finite_chartPoints (T : Chart D U A B d w k) :
    FiniteAtlas U ↔ Finite (Spec (CommRingCat.of qbar) ⟶ D.U) :=
  Set.finite_coe_iff.symm.trans (chartPointEquiv T).finite_iff.symm

theorem card_chartPoints_le_finrank (T : Chart D U A B d w k)
    [FiniteDimensional qbar (qbar ⊗[ℤ] U)] :
    Nat.card (Spec (CommRingCat.of qbar) ⟶ D.U) ≤ Module.finrank qbar (qbar ⊗[ℤ] U) := by
  rw [Nat.card_congr (chartPointEquiv T)]
  exact card_le_finrank U

/-- Bound the batch index count in `can_enumerate_generic`, allowing repeated input points. -/
theorem batchCount_le_finrank (T : Chart D U A B d w k) [FiniteDimensional qbar (qbar ⊗[ℤ] U)]
    {a m : ℕ} {z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U)}
    (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) :
    m ≤ Module.finrank qbar (qbar ⊗[ℤ] U) := by
  have := (iff_finite_chartPoints T).mp (of_finiteDimensional U)
  have hinj : Function.Injective (fun i => z (g i).val) := by
    intro i j hij
    apply g.injective
    apply Subtype.ext
    apply OrbitChart.first_eq (g i).property (g j).property
    change z (g i).val = z (g j).val at hij
    rw [hij]
    exact OrbitChart.rel_refl _
  exact le_trans (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj)
    (card_chartPoints_le_finrank T)

/-- The actual chart already supplies the required finite family of generators. -/
theorem iff_krullDimLE_zero_of_chart (T : Chart D U A B d w k) :
    FiniteAtlas U ↔ Ring.KrullDimLE 0 (qbar ⊗[ℤ] U) := by
  classical
  have : Algebra.FiniteType ℤ U := by
    refine ⟨⟨(Set.finite_range T.l).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    exact T.joint_adjoin
  exact iff_krullDimLE_zero U
end Chart

#print axioms Point
#print axioms pointEquiv
#print axioms iff_finite_algHom
#print axioms pointEquivRingHom
#print axioms iff_finite_ringHom
#print axioms of_finiteDimensional
#print axioms card_le_finrank
#print axioms kernelPoint
#print axioms kernelPoint_injective
#print axioms kernelPoint_surjective
#print axioms of_finite_maximalSpectrum
#print axioms of_isArtinianRing
#print axioms of_krullDimLE_zero
#print axioms krullDimLE_zero_of_finite_maximalSpectrum
#print axioms pointEquivMaximalSpectrum
#print axioms iff_finite_maximalSpectrum
#print axioms iff_krullDimLE_zero
#print axioms iff_finiteDimensional
#print axioms iff_isArtinianRing
#print axioms chartPointEquiv
#print axioms iff_finite_chartPoints
#print axioms card_chartPoints_le_finrank
#print axioms batchCount_le_finrank
#print axioms iff_krullDimLE_zero_of_chart

end
end Positive.Output.FiniteAtlas

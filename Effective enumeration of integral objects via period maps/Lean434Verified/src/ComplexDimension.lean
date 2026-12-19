import FiniteAtlas
import EffectiveClasses
import PositiveRETGoodCover
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Complex dimension of the input atlas

We base change the entire affine chart. Dimension at most zero includes the empty
chart and allows nilpotents. The topology on `D.U.pt ℂ` is the analytic topology.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace Positive.Output.FiniteAtlas
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 3000

variable (U : Type) [CommRing U]

/-- Finite-dimensionality both ascends and descends along the field extension. -/
theorem finiteDimensional_iff_complex :
    FiniteDimensional qbar (qbar ⊗[ℤ] U) ↔ FiniteDimensional ℂ (ℂ ⊗[ℤ] U) := by
  let e := (Algebra.TensorProduct.cancelBaseChange ℤ qbar ℂ ℂ U).toLinearEquiv
  constructor
  · intro h
    exact Module.Finite.equiv e
  · intro h
    have : Module.Finite ℂ (ℂ ⊗[qbar] (qbar ⊗[ℤ] U)) := Module.Finite.equiv e.symm
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat ℂ

/-- No finite type assumption is needed in this direction. -/
theorem of_complex_finiteDimensional [FiniteDimensional ℂ (ℂ ⊗[ℤ] U)] : FiniteAtlas U := by
  have := (finiteDimensional_iff_complex U).mpr inferInstance
  exact of_finiteDimensional U

/-- Equality of the two geometric lengths when the atlas is zero-dimensional. -/
theorem finrank_complex :
    Module.finrank ℂ (ℂ ⊗[ℤ] U) = Module.finrank qbar (qbar ⊗[ℤ] U) := by
  rw [← (Algebra.TensorProduct.cancelBaseChange ℤ qbar ℂ ℂ U).toLinearEquiv.finrank_eq,
    Module.finrank_baseChange]

section FiniteType
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℤ] U)]

/-- Only the complex fibre needs to be of finite type. -/
theorem finiteType_of_complex : Algebra.FiniteType qbar (qbar ⊗[ℤ] U) := by
  have : Algebra.FiniteType ℂ (ℂ ⊗[qbar] (qbar ⊗[ℤ] U)) :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.cancelBaseChange ℤ qbar ℂ ℂ U).symm
  exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat ℂ

theorem iff_complex_finiteDimensional :
    FiniteAtlas U ↔ FiniteDimensional ℂ (ℂ ⊗[ℤ] U) :=
  have := finiteType_of_complex U
  (iff_finiteDimensional U).trans (finiteDimensional_iff_complex U)

theorem iff_complex_krullDimLE_zero : FiniteAtlas U ↔ Ring.KrullDimLE 0 (ℂ ⊗[ℤ] U) :=
  (iff_complex_finiteDimensional U).trans (Module.finite_iff_krullDimLE_zero ℂ _)
end FiniteType

/-- Closed points detect the dimension of a finite type scheme over an algebraically
closed field. In the reverse direction the entire underlying space is finite. -/
theorem finite_ratPt_iff_dimension {F : Type} [Field F] [IsAlgClosed F] (X : SchFT F) :
    Finite X.ratPt ↔ topologicalKrullDim X.X ≤ 0 := by
  constructor
  · intro h
    have hc := X.ratPtEquivClosed.finite_iff.mp h
    have := LocallyOfFiniteType.jacobsonSpace X.π
    have : DiscreteTopology X.X := JacobsonSpace.discreteTopology (Set.finite_coe_iff.mp hc)
    exact topologicalKrullDim_zero_of_discreteTopology X.X
  · intro h
    have := QuasiCompact.compactSpace_of_compactSpace X.π
    have := LocallyOfFiniteType.isLocallyNoetherian X.π
    have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
    have : Finite X.X := finite_of_compact_of_discrete
    exact Finite.of_injective _ X.support_injective

/-- A continuous map from the analytic points of a complex variety into a totally
disconnected space takes only finitely many values, one per nonempty cover member. -/
theorem finite_range_of_totallyDisconnected (X : SchFT ℂ) {Y : Type} [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] (f : X.ratPt → Y) (hf : Continuous f) :
    (Set.range f).Finite := by
  obtain ⟨n, V, hv, hc, -⟩ := ret_good_cover X
  have hfin (i : Fin n) : (f '' V i).Finite := by
    by_cases hi : (V i).Nonempty
    · have := hc i hi
      have hcon : IsConnected (V i) := isConnected_iff_connectedSpace.mpr inferInstance
      exact (hcon.isPreconnected.image f hf.continuousOn).subsingleton.finite
    · rw [Set.not_nonempty_iff_eq_empty.mp hi, Set.image_empty]
      exact Set.finite_empty
  apply (Set.finite_iUnion hfin).subset
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := hv.cover x
  exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩

/-- The image of a finite algebra in a field is integral. Over an algebraically
closed base it consists entirely of scalars, even when the source is nonreduced. -/
theorem descends_to_algClosed {F R E : Type} [Field F] [IsAlgClosed F] [CommRing R]
    [Algebra F R] [FiniteDimensional F R] [Field E] [Algebra F E] (f : R →ₐ[F] E) :
    ∃ g : R →ₐ[F] F, (Algebra.ofId F E).comp g = f := by
  have : Module.Finite F f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let e := AlgEquiv.ofBijective (Algebra.ofId F f.range)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := f.range))
  exact ⟨e.symm.toAlgHom.comp f.rangeRestrict,
    AlgHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (f.rangeRestrict x))⟩

/-- Extension of the geometric points used in the output list to complex points. -/
def toComplex (X : Scheme.{0}) (z : Sp qbar ⟶ X) : X.pt ℂ :=
  ⟨Sp.map (algebraMap qbar ℂ) ≫ z⟩

theorem toComplex_injective (X : Scheme.{0}) : Function.Injective (toComplex X) := by
  intro x y h
  have he : (⟨x⟩ : X.pt qbar) = ⟨y⟩ :=
    Scheme.pt.map_field_injective (algebraMap qbar ℂ) h
  exact congrArg Scheme.pt.hom he

section Chart
variable {U} {S : Scheme.{0}} {D : Atlas S} {A B : Type} [CommRing A] [CommRing B]
  [Algebra U A] {d w k : ℕ} (T : Chart D U A B d w k)

include T in
theorem complex_finiteType_of_chart : Algebra.FiniteType ℂ (ℂ ⊗[ℤ] U) := by
  classical
  have : Algebra.FiniteType ℤ U := by
    refine ⟨⟨(Set.finite_range T.l).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    exact T.joint_adjoin
  infer_instance

include T in
theorem iff_complex_krullDimLE_zero_of_chart : FiniteAtlas U ↔ Ring.KrullDimLE 0 (ℂ ⊗[ℤ] U) :=
  have := complex_finiteType_of_chart T
  iff_complex_krullDimLE_zero U

/-- The complex scheme in the geometric criterion is the product with the actual atlas. -/
def complexChartIso : Sp (ℂ ⊗[ℤ] U) ≅ Sp ℂ ⨯ D.U := by
  let f := Sp.map (algebraMap ℤ ℂ)
  let g := Sp.map (algebraMap ℤ U)
  have sq : IsPullback prod.fst prod.snd f g := by
    refine .mk' (AlgebraicGeometry.specZIsTerminal.hom_ext ..) (fun _ _ _ => prod.hom_ext) ?_
    exact fun _ a b _ => ⟨prod.lift a b, prod.lift_fst .., prod.lift_snd ..⟩
  exact (Sp.pb_tensor ℤ ℂ U).isoPullback ≪≫ sq.isoPullback.symm ≪≫
    asIso (prod.map (𝟙 (Sp ℂ)) T.u.inv)

include T in
theorem iff_complex_dimension :
    FiniteAtlas U ↔ topologicalKrullDim (Sp ℂ ⨯ D.U : Scheme.{0}) ≤ 0 := by
  rw [iff_complex_krullDimLE_zero_of_chart T, Ring.KrullDimLE, Order.krullDimLE_iff,
    ← ringKrullDim, Nat.cast_zero, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← IsHomeomorph.topologicalKrullDim_eq _
      (complexChartIso T).hom.homeomorph.isHomeomorph]
  rfl

include T in
theorem chart_prod_sft : IsSFT (prod.fst : Sp ℂ ⨯ D.U ⟶ Sp ℂ) := by
  have : IsAffine D.U := IsAffine.of_isIso T.u.hom
  have := chart_lft T
  have hs : IsSFT (terminal.from D.U) := {}
  exact MorphismProperty.of_isPullback (P := @IsSFT)
    (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U).flip hs

include T in
theorem iff_complex_finite_points : FiniteAtlas U ↔ Finite (D.U.pt ℂ) := by
  have := chart_prod_sft T
  let X : SchFT ℂ := ⟨Sp ℂ ⨯ D.U, prod.fst⟩
  let e : X.ratPt ≃ₜ D.U.pt ℂ := Scheme.anFstHomeomorph D.U (Sp.pt (RingHom.id ℂ))
  exact (iff_complex_dimension T).trans
    ((finite_ratPt_iff_dimension X).symm.trans e.toEquiv.finite_iff)

include T in
theorem iff_complex_totallyDisconnected :
    FiniteAtlas U ↔ TotallyDisconnectedSpace (D.U.pt ℂ) := by
  rw [iff_complex_finite_points T]
  constructor
  · intro h
    have : IsAffine D.U := IsAffine.of_isIso T.u.hom
    have : DiscreteTopology (D.U.pt ℂ) := inferInstance
    infer_instance
  · intro h
    have := chart_prod_sft T
    let X : SchFT ℂ := ⟨Sp ℂ ⨯ D.U, prod.fst⟩
    let e : X.ratPt ≃ₜ D.U.pt ℂ := Scheme.anFstHomeomorph D.U (Sp.pt (RingHom.id ℂ))
    have hf := finite_range_of_totallyDisconnected X e e.continuous
    rw [Set.range_eq_univ.mpr e.surjective] at hf
    exact Set.finite_univ_iff.mp hf

include T in
theorem iff_complex_discrete : FiniteAtlas U ↔ DiscreteTopology (D.U.pt ℂ) := by
  constructor
  · intro h
    have := (iff_complex_finite_points T).mp h
    have : IsAffine D.U := IsAffine.of_isIso T.u.hom
    infer_instance
  · intro h
    exact (iff_complex_totallyDisconnected T).mpr inferInstance

/-- Evaluation on the actual generators of the chart. -/
def complexCoordinates (x : D.U.pt ℂ) : Fin k → ℂ :=
  fun j => (T.u.hom.pt x).toRingHom (T.l j)

theorem complexCoordinates_injective : Function.Injective (complexCoordinates T) := by
  intro x y h
  apply Scheme.pt.ext
  apply coord_inj T.u
  exact T.source_ext fun j => congrFun h j

theorem continuous_complexCoordinates (j : Fin k) :
    Continuous fun x => complexCoordinates T x j :=
  Sp.continuous_toRingHom T.u.hom.continuous_pt (T.l j)

/-- Only the separate coordinate projections need be small. Connected sets of
analytic points then have constant coordinates, and the generators separate points. -/
theorem iff_complex_small_projections : FiniteAtlas U ↔
    ∀ j, Cardinal.mk (Set.range fun x => complexCoordinates T x j) < Cardinal.continuum := by
  constructor
  · intro h j
    have := (iff_complex_finite_points T).mp h
    exact Cardinal.mk_range_le.trans_lt (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)
  · intro h
    apply (iff_complex_totallyDisconnected T).mpr
    rw [totallyDisconnectedSpace_iff]
    intro V _ hV x hx y hy
    apply complexCoordinates_injective T
    funext j
    let f : D.U.pt ℂ → ℂ := fun z => complexCoordinates T z j
    have : TotallySeparatedSpace (Set.range f) :=
      CompletelyRegularSpace.totallySeparatedSpace_of_cardinalMk_lt_continuum (h j)
    have hd : IsTotallyDisconnected (Set.range f) :=
      totallyDisconnectedSpace_subtype_iff.mp inferInstance
    exact hd (f '' V) (Set.image_subset_range f V)
      (hV.image f (continuous_complexCoordinates T j).continuousOn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

include T in
theorem iff_complex_small : FiniteAtlas U ↔ Cardinal.mk (D.U.pt ℂ) < Cardinal.continuum := by
  constructor
  · intro h
    have := (iff_complex_finite_points T).mp h
    exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  · intro h
    exact (iff_complex_small_projections T).mpr fun _ => Cardinal.mk_range_le.trans_lt h

include T in
theorem iff_complex_countable : FiniteAtlas U ↔ Countable (D.U.pt ℂ) := by
  constructor
  · intro h
    have := (iff_complex_finite_points T).mp h
    infer_instance
  · intro h
    exact (iff_complex_small T).mpr (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)

include T in
/-- There is no intermediate infinite cardinality, without the continuum hypothesis. -/
theorem complex_positive_iff_continuum :
    0 < topologicalKrullDim (Sp ℂ ⨯ D.U : Scheme.{0}) ↔
      Cardinal.mk (D.U.pt ℂ) = Cardinal.continuum := by
  have upper : Cardinal.mk (D.U.pt ℂ) ≤ Cardinal.continuum := by
    refine (Cardinal.mk_le_of_injective (complexCoordinates_injective T)).trans ?_
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_complex]
    exact (Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0).trans
      Cardinal.continuum_power_aleph0.le
  rw [← not_le, ← iff_complex_dimension T, iff_complex_small T, not_lt]
  exact ⟨fun h => upper.antisymm h, fun h => h.ge⟩

include T in
theorem krullDimLE_zero_iff_complex :
    Ring.KrullDimLE 0 (qbar ⊗[ℤ] U) ↔ Ring.KrullDimLE 0 (ℂ ⊗[ℤ] U) :=
  (iff_krullDimLE_zero_of_chart T).symm.trans (iff_complex_krullDimLE_zero_of_chart T)

include T in
/-- In the finite case every complex point of the actual atlas is defined over
`qbar`. Its preimage under extension is unique by `toComplex_injective`. -/
theorem toComplex_surjective (h : FiniteAtlas U) : Function.Surjective (toComplex D.U) := by
  have := complex_finiteType_of_chart T
  have := finiteType_of_complex U
  have := (iff_finiteDimensional U).mp h
  intro x
  let f := coord T.u x.hom
  let e := Algebra.TensorProduct.liftEquivRight ℤ qbar U ℂ
  obtain ⟨g, hg⟩ := descends_to_algClosed (e f.toIntAlgHom)
  let y := ((Algebra.TensorProduct.liftEquivRight ℤ qbar U qbar).symm g).toRingHom
  have hy : (algebraMap qbar ℂ).comp y = f := by
    have hh := congrArg e.symm hg
    rw [Equiv.symm_apply_apply] at hh
    exact congrArg AlgHom.toRingHom hh
  refine ⟨Sp.map y ≫ T.u.inv, Scheme.pt.ext ?_⟩
  apply (cancel_mono T.u.hom).mp
  change (Sp.map (algebraMap qbar ℂ) ≫ Sp.map y ≫ T.u.inv) ≫ T.u.hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Sp.map_comp, hy]
  exact coord_spec T.u x.hom

include T in
theorem iff_complex_surjective : FiniteAtlas U ↔ Function.Surjective (toComplex D.U) := by
  refine ⟨toComplex_surjective T, fun h => (iff_complex_countable T).mpr ?_⟩
  have hi : Function.Injective (fun z : Sp qbar ⟶ D.U => fun j => coord T.u z (T.l j)) := by
    intro x y he
    exact coord_inj T.u (T.source_ext fun j => congrFun he j)
  have : Countable qbar := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ qbar).mono fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)
  have := hi.countable
  exact h.countable

/-- In particular the comparison is a bijection on the very morphisms indexed by `z`. -/
def complexPointEquiv (T : Chart D U A B d w k) (h : FiniteAtlas U) : (Sp qbar ⟶ D.U) ≃ D.U.pt ℂ :=
  Equiv.ofBijective _ ⟨toComplex_injective D.U, toComplex_surjective T h⟩

include T in
theorem card_complex_le_finrank (h : FiniteAtlas U) :
    Nat.card (D.U.pt ℂ) ≤ Module.finrank ℂ (ℂ ⊗[ℤ] U) := by
  have := complex_finiteType_of_chart T
  have := finiteType_of_complex U
  have := (iff_finiteDimensional U).mp h
  rw [← Nat.card_congr (complexPointEquiv T h), finrank_complex]
  exact card_chartPoints_le_finrank T

include T in
/-- A bound for the number of batches, including the case of an empty chart. -/
theorem batchCount_le_complex_card (h : FiniteAtlas U)
    {a m : ℕ} {z : Fin a → (Sp qbar ⟶ D.U)}
    (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) :
    m ≤ Nat.card (D.U.pt ℂ) := by
  have := (iff_complex_finite_points T).mp h
  have hi : Function.Injective (fun i => toComplex D.U (z (g i).val)) := by
    intro i j he
    apply g.injective
    apply Subtype.ext
    apply OrbitChart.first_eq (g i).property (g j).property
    rw [toComplex_injective D.U he]
    exact OrbitChart.rel_refl _
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hi

end Chart

#print axioms finiteDimensional_iff_complex
#print axioms of_complex_finiteDimensional
#print axioms finrank_complex
#print axioms finiteType_of_complex
#print axioms iff_complex_finiteDimensional
#print axioms iff_complex_krullDimLE_zero
#print axioms finite_ratPt_iff_dimension
#print axioms finite_range_of_totallyDisconnected
#print axioms descends_to_algClosed
#print axioms toComplex
#print axioms toComplex_injective
#print axioms complex_finiteType_of_chart
#print axioms iff_complex_krullDimLE_zero_of_chart
#print axioms complexChartIso
#print axioms iff_complex_dimension
#print axioms chart_prod_sft
#print axioms iff_complex_finite_points
#print axioms iff_complex_totallyDisconnected
#print axioms iff_complex_discrete
#print axioms complexCoordinates
#print axioms complexCoordinates_injective
#print axioms continuous_complexCoordinates
#print axioms iff_complex_small_projections
#print axioms iff_complex_small
#print axioms iff_complex_countable
#print axioms complex_positive_iff_continuum
#print axioms krullDimLE_zero_iff_complex
#print axioms toComplex_surjective
#print axioms iff_complex_surjective
#print axioms complexPointEquiv
#print axioms card_complex_le_finrank
#print axioms batchCount_le_complex_card

end
end Positive.Output.FiniteAtlas

open NumberField OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open FiniteAtlas
noncomputable section
section
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- A positive-dimensional closed subscheme cannot lie in the zero-dimensional
complex atlas. Thus the positive-dimensional step needs no separate zero case. -/
theorem selected_of_complex_dimension
    (h : topologicalKrullDim (Sp ℂ ⨯ D.U : Scheme.{0}) ≤ 0) : SelectedStep D := by
  intro W a _ hd _ hc
  have hle := (prod.lift W.π a).isClosedEmbedding.isInducing.topologicalKrullDim_le
  exact (hd.not_ge (hle.trans h)).elim

/-- Drop the last disjunct of the existing enumeration front end without losing inputs. -/
theorem input_iff_without_zero :
    (Modification.CoversCurves T ∨ SelectedStep D ∨ Ring.KrullDimLE 0 (qbar ⊗[ℤ] U)) ↔
      (Modification.CoversCurves T ∨ SelectedStep D) := by
  refine or_congr Iff.rfl ⟨?_, Or.inl⟩
  exact Or.rec id fun h => selected_of_complex_dimension
    ((iff_complex_dimension T).mp ((iff_krullDimLE_zero_of_chart T).mpr h))
end

open Descent OAI.NumberTheory.Transcendence.Effective
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

/-- The user-facing task returns the actual batches and both class counts. The
geometric premise has no data channel. Neither points nor a length bound are input. -/
theorem can_enumerate_small_complex :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : Cardinal.mk (D.U.pt ℂ) < Cardinal.continuum),
      SOME (m : ℕ) (L : Fin m → Batch D),
        ensureE (CorrectRows b L ∧ Finite (Classes D) ∧ Nat.card (Classes D) = ∑ i, (L i).t ∧
            m ≤ Nat.card (D.U.pt ℂ) ∧ Nat.card (D.U.pt ℂ) ≤ Module.finrank ℂ (ℂ ⊗[ℤ] U))
          (getE (Nat.card (Classes D)) ∧ₑ getE (Nat.card ↥(eligible D b)) ∧ₑ getE m ∧ₑ
            (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_and_count
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ hsmall
  have hf := (iff_complex_small T).mpr hsmall
  have hs := selected_of_complex_dimension ((iff_complex_dimension T).mp hf)
  eff_obtain a z m g L h (out) := run K s d w k D U A B T b hi hb v p q hv hp hq r Q he
    (Or.inr (Or.inl hs))
  all_goals try eff
  eff_use m
  eff_use L
  eff_split
  · eff
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, batchCount_le_complex_card T hf g,
    card_complex_le_finrank T hf⟩

#print axioms selected_of_complex_dimension
#print axioms input_iff_without_zero
#print axioms can_enumerate_small_complex
end
end Positive.Output

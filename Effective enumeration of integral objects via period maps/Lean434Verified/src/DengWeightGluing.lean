import DengWeightRestrict
import DengMetricIso
import DengLineMonic
import DengWeightHiggsChange
import DengExtraHiggs

/-! # Zero-weight stalks in overlapping frames

A change of coordinates is specified on the punctured overlap, not on the boundary.
The maps between the original stalks are compared by restricting their outputs back
into a common neighbourhood. Matrix products act on columns, so the second change
multiplies on the left. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped Matrix TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {y : Y.ratPt} {U U' U'' S T : Set Y.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Columns are the old coordinate vectors expressed in the new frame. -/
def weightMatrix (a : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' a.toLinearMap

theorem weightMatrix_trans (a b : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    weightMatrix (a.trans b) = weightMatrix b * weightMatrix a :=
  LinearMap.toMatrix'_comp b.toLinearMap a.toLinearMap

section Change
variable {V W P : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  [∀ p, SeminormedAddCommGroup (P p)] [∀ p, NormedSpace ℂ (P p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] W p}
  {l : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] P p}
  {A B C : OffOn D U → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}

/-- Only entrywise holomorphicity and preservation of measured norms on the punctured germ. -/
def IsWeightChange (m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p)
    (n : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] W p) (y : Y.ratPt)
    (A : OffOn D U → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : Prop :=
  (∀ᶠ p in punctOn D y U, ∀ i j, HolAt (fun q ↦ weightMatrix (A q) j i) p) ∧
  ∀ᶠ p in punctOn D y U, ∀ v, ‖n p (A p v)‖ = ‖m p v‖

namespace IsWeightChange

theorem restrict (hA : IsWeightChange m n y A) (hT : T ∈ 𝓝 y) (i : T ⊆ U) :
    IsWeightChange (restrictMetric i m) (restrictMetric i n) y (A ∘ OffOn.incl i) := by
  have ht : Tendsto (OffOn.incl i) (punctOn D y T) (punctOn D y U) :=
    (map_punctOn_incl D hT i).le
  refine ⟨?_, ht.eventually hA.2⟩
  filter_upwards [ht.eventually hA.1] with p hp a b
  exact (hp a b).comp (regAt_subtype.mpr regAt_subtype_val)

theorem symm (hA : IsWeightChange m n y A) :
    IsWeightChange n m y (fun p ↦ (A p).symm) := by
  constructor
  · filter_upwards [hA.1] with p hp using hol_inverse_matrix A hp
  filter_upwards [hA.2] with p hp v
  simpa using (hp ((A p).symm v)).symm

theorem higgsNear (hA : IsWeightChange m n y A) (hD : IsClosed D) :
    HiggsNear m n y (fun p ↦ (A p).toLinearMap) := by
  apply HiggsNear.of_bounded hD hA.1 one_pos
  filter_upwards [hA.2] with p hp v
  rw [one_mul]; exact (hp v).le

theorem trans (hA : IsWeightChange m n y A) (hB : IsWeightChange n l y B) (hD : IsClosed D) :
    IsWeightChange m l y (fun p ↦ (A p).trans (B p)) := by
  refine ⟨((hB.higgsNear hD).comp (hA.higgsNear hD) hD).hol, ?_⟩
  filter_upwards [hA.2, hB.2] with p ha hb v using (hb (A p v)).trans (ha v)

/-- The unique isomorphism furnished by `weight_metric_iso`. -/
def equiv (hA : IsWeightChange m n y A) (hD : IsClosed D) :
    weightStalk m y ≃ₗ[HolOs y] weightStalk n y :=
  (weight_metric_iso (m := m) (n := n) (y := y) hD A hA.1 hA.2).exists.choose

theorem equiv_apply (hA : IsWeightChange m n y A) (hD : IsClosed D) (g : weightStalk m y) :
    (hA.equiv hD g).val = puncturedAction y (fun p ↦ (A p).toLinearMap) g.val :=
  (weight_metric_iso (m := m) (n := n) (y := y) hD A hA.1 hA.2).exists.choose_spec g

theorem equiv_rep (hA : IsWeightChange m n y A) (hD : IsClosed D)
    {s : OffOn D U → ι → ℂ} (hs : WeightNear m y s) :
    (hA.equiv hD ⟨↑s, s, hs, rfl⟩).val = ↑(fun p ↦ weightMatrix (A p) *ᵥ s p) := by
  rw [hA.equiv_apply hD]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦
    (LinearMap.toMatrix'_mulVec (A p).toLinearMap (s p)).symm)

theorem equiv_congr (hA : IsWeightChange m n y A) (hC : IsWeightChange m n y C)
    (hD : IsClosed D) (he : ∀ᶠ p in punctOn D y U, weightMatrix (A p) = weightMatrix (C p)) :
    hA.equiv hD = hC.equiv hD := by
  apply LinearEquiv.ext
  rintro ⟨_, s, hs, rfl⟩
  apply Subtype.ext
  rw [hA.equiv_rep hD hs, hC.equiv_rep hD hs]
  exact Germ.coe_eq.mpr (he.mono fun p hp ↦ congrArg (· *ᵥ s p) hp)

theorem equiv_trans (hA : IsWeightChange m n y A) (hB : IsWeightChange n l y B)
    (hD : IsClosed D) :
    (hA.equiv hD).trans (hB.equiv hD) = (hA.trans hB hD).equiv hD := by
  apply LinearEquiv.ext
  rintro ⟨_, s, hs, rfl⟩
  apply Subtype.ext
  rw [LinearEquiv.trans_apply, equiv_apply, equiv_apply, equiv_apply]
  rfl

theorem equiv_symm (hA : IsWeightChange m n y A) (hD : IsClosed D) :
    (hA.equiv hD).symm = hA.symm.equiv hD := by
  apply LinearEquiv.ext
  rintro ⟨_, s, hs, rfl⟩
  apply (hA.equiv hD).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [equiv_apply, equiv_apply]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦ ((A p).apply_symm_apply (s p)).symm)

/-- The restriction square, including the induced metrics on the smaller domain. -/
theorem equiv_restrict (hA : IsWeightChange m n y A) (hD : IsClosed D) (hT : T ∈ 𝓝 y)
    (i : T ⊆ U) :
    (hA.equiv hD).trans (weightRestrictEquiv n hT i) =
      (weightRestrictEquiv m hT i).trans ((hA.restrict hT i).equiv hD) := by
  apply LinearEquiv.ext
  rintro ⟨_, s, hs, rfl⟩
  apply Subtype.ext
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, weightRestrictEquiv_apply,
    equiv_apply, equiv_apply, weightRestrictEquiv_apply]
  rfl

end IsWeightChange
end Change

section Overlap
variable {V : OffOn D U → Type*} {W : OffOn D U' → Type*} {P : OffOn D U'' → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  [∀ p, SeminormedAddCommGroup (P p)] [∀ p, NormedSpace ℂ (P p)]
  (hD : IsClosed D)
  (m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p)
  (n : (p : OffOn D U') → (ι → ℂ) →ₗ[ℂ] W p)
  (l : (p : OffOn D U'') → (ι → ℂ) →ₗ[ℂ] P p)
  (hS : S ∈ 𝓝 y) (i : S ⊆ U) (j : S ⊆ U') (k : S ⊆ U'')
  {A B : OffOn D S → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
  (hA : IsWeightChange (restrictMetric i m) (restrictMetric j n) y A)
  (hB : IsWeightChange (restrictMetric j n) (restrictMetric k l) y B)

/-- Between *original* stalks; no choice of a section outside `S` occurs in its specification. -/
def weightOverlap : weightStalk m y ≃ₗ[HolOs y] weightStalk n y :=
  ((weightRestrictEquiv m hS i).trans (hA.equiv hD)).trans (weightRestrictEquiv n hS j).symm

theorem weightOverlap_apply (g : weightStalk m y) :
    weightRestrictEquiv n hS j (weightOverlap hD m n hS i j hA g) =
      hA.equiv hD (weightRestrictEquiv m hS i g) := by
  simp only [weightOverlap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- Shrinking the overlap has no effect on the map between the original stalks. -/
theorem weightOverlap_restrict (hT : T ∈ 𝓝 y) (r : T ⊆ S) :
    weightOverlap hD m n hS i j hA =
      weightOverlap hD m n hT (r.trans i) (r.trans j) (hA.restrict hT r) := by
  apply LinearEquiv.ext
  intro g
  apply (weightRestrictEquiv n hT (r.trans j)).injective
  rw [weightOverlap_apply, ← weightRestrictEquiv_trans (m := n) hS j hT r,
    ← weightRestrictEquiv_trans (m := m) hS i hT r]
  erw [LinearEquiv.trans_apply, weightOverlap_apply]
  exact DFunLike.congr_fun (hA.equiv_restrict hD hT r) (weightRestrictEquiv m hS i g)

/-- Composition on a common neighbourhood, using the actual product transition. -/
theorem weightOverlap_trans :
    (weightOverlap hD m n hS i j hA).trans (weightOverlap hD n l hS j k hB) =
      weightOverlap hD m l hS i k (hA.trans hB hD) := by
  apply LinearEquiv.ext
  intro g
  apply (weightRestrictEquiv l hS k).injective
  rw [LinearEquiv.trans_apply, weightOverlap_apply, weightOverlap_apply,
    weightOverlap_apply, ← hA.equiv_trans hB hD]
  rfl

/-- On the common puncture the image of a representative is ordinary matrix multiplication. -/
theorem weightOverlap_rep {s : OffOn D U → ι → ℂ} (hs : WeightNear m y s) :
    (weightRestrictEquiv n hS j (weightOverlap hD m n hS i j hA ⟨↑s, s, hs, rfl⟩)).val =
      ↑(fun p ↦ weightMatrix (A p) *ᵥ s (OffOn.incl i p)) := by
  rw [weightOverlap_apply, weightRestrictEquiv_mk hS i hs]
  exact hA.equiv_rep hD (hs.restrict hS i)

theorem weightOverlap_symm :
    (weightOverlap hD m n hS i j hA).symm = weightOverlap hD n m hS j i hA.symm := by
  rw [weightOverlap, weightOverlap, ← hA.equiv_symm hD]
  rfl

theorem weightOverlap_congr {C : OffOn D S → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    (hC : IsWeightChange (restrictMetric i m) (restrictMetric j n) y C)
    (he : ∀ᶠ p in punctOn D y S, weightMatrix (A p) = weightMatrix (C p)) :
    weightOverlap hD m n hS i j hA = weightOverlap hD m n hS i j hC := by
  unfold weightOverlap
  rw [hA.equiv_congr hC hD he]

/-- The three changes may be given on different pairwise overlaps. Only a matrix identity
on the punctured germ of a common neighbourhood `T` is needed. -/
theorem weightOverlap_cocycle {S' S'' : Set Y.ratPt}
    (hS' : S' ∈ 𝓝 y) (j' : S' ⊆ U') (k' : S' ⊆ U'')
    (hS'' : S'' ∈ 𝓝 y) (i'' : S'' ⊆ U) (k'' : S'' ⊆ U'')
    {B' : OffOn D S' → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {C : OffOn D S'' → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    (hB' : IsWeightChange (restrictMetric j' n) (restrictMetric k' l) y B')
    (hC : IsWeightChange (restrictMetric i'' m) (restrictMetric k'' l) y C)
    (hT : T ∈ 𝓝 y) (r : T ⊆ S) (r' : T ⊆ S') (r'' : T ⊆ S'')
    (he : ∀ᶠ p in punctOn D y T,
      weightMatrix (B' (OffOn.incl r' p)) * weightMatrix (A (OffOn.incl r p)) =
        weightMatrix (C (OffOn.incl r'' p))) :
    (weightOverlap hD m n hS i j hA).trans (weightOverlap hD n l hS' j' k' hB') =
      weightOverlap hD m l hS'' i'' k'' hC := by
  rw [weightOverlap_restrict hD m n hS i j hA hT r,
    weightOverlap_restrict hD n l hS' j' k' hB' hT r',
    weightOverlap_restrict hD m l hS'' i'' k'' hC hT r'', weightOverlap_trans]
  apply weightOverlap_congr
  filter_upwards [he] with p hp
  rw [weightMatrix_trans]
  exact hp

end Overlap

section Frames
variable {E : Off D → Type*} [∀ p, SeminormedAddCommGroup (E p)] [∀ p, NormedSpace ℂ (E p)]
  (e : (p : OffOn D U) → (ι → ℂ) ≃ₗ[ℂ] E p.val)
  (f : (p : OffOn D U') → (ι → ℂ) ≃ₗ[ℂ] E p.val)
  (g : (p : OffOn D U'') → (ι → ℂ) ≃ₗ[ℂ] E p.val)

/-- The metric in a frame is measured in the original, possibly varying fibre. -/
abbrev weightFrameMetric := fun p ↦ (e p).toLinearMap

/-- Actual coordinate change `f⁻¹ e` on the pairwise intersection. -/
def weightFrameChange (p : OffOn D (U ∩ U')) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  (e (OffOn.incl Set.inter_subset_left p)).trans (f (OffOn.incl Set.inter_subset_right p)).symm

/-- Cancelling the middle frame proves the matrix relation, without any cocycle assumption. -/
theorem weightFrameChange_cocycle (p : OffOn D (U ∩ U' ∩ U'')) :
    weightMatrix (weightFrameChange f g (OffOn.incl
      (Set.inter_subset_inter Set.inter_subset_right (Set.Subset.refl U'')) p)) *
      weightMatrix (weightFrameChange e f (OffOn.incl Set.inter_subset_left p)) =
    weightMatrix (weightFrameChange e g (OffOn.incl
      (Set.inter_subset_inter Set.inter_subset_left (Set.Subset.refl U'')) p)) := by
  rw [← weightMatrix_trans]
  congr 1
  apply LinearEquiv.ext
  intro v
  simp only [weightFrameChange, LinearEquiv.trans_apply, OffOn.incl, LinearEquiv.apply_symm_apply]

/-- No regularity of any chosen frame across `D` is imposed. -/
def WeightFrameHol (y : Y.ratPt) : Prop :=
  ∀ᶠ p in punctOn D y (U ∩ U'), ∀ i j, HolAt (fun q ↦ weightMatrix (weightFrameChange e f q) j i) p

theorem WeightFrameHol.isWeightChange (ha : WeightFrameHol e f y) :
    IsWeightChange (restrictMetric (Set.inter_subset_left (t := U')) (weightFrameMetric e))
      (restrictMetric Set.inter_subset_right (weightFrameMetric f)) y (weightFrameChange e f) := by
  refine ⟨ha, Eventually.of_forall fun p v ↦ ?_⟩
  exact congrArg norm ((f (OffOn.incl Set.inter_subset_right p)).apply_symm_apply _)

variable (hD : IsClosed D) (hU : U ∈ 𝓝 y) (hU' : U' ∈ 𝓝 y) (hU'' : U'' ∈ 𝓝 y)
  (hef : WeightFrameHol e f y) (hfg : WeightFrameHol f g y) (heg : WeightFrameHol e g y)

/-- The map on the two original coordinate stalks, not just their restrictions. -/
def weightFrameOverlap :
    weightStalk (weightFrameMetric e) y ≃ₗ[HolOs y] weightStalk (weightFrameMetric f) y :=
  weightOverlap hD _ _ (inter_mem hU hU') Set.inter_subset_left Set.inter_subset_right
    (WeightFrameHol.isWeightChange e f hef)

/-- Triple-overlap descent from three frames. Even norm preservation follows from the frames. -/
theorem weightFrameOverlap_cocycle :
    (weightFrameOverlap e f hD hU hU' hef).trans (weightFrameOverlap f g hD hU' hU'' hfg) =
      weightFrameOverlap e g hD hU hU'' heg := by
  unfold weightFrameOverlap
  apply weightOverlap_cocycle (hT := inter_mem (inter_mem hU hU') hU'')
    (r := Set.inter_subset_left)
    (r' := Set.inter_subset_inter Set.inter_subset_right (Set.Subset.refl U''))
    (r'' := Set.inter_subset_inter Set.inter_subset_left (Set.Subset.refl U''))
  exact Eventually.of_forall (weightFrameChange_cocycle e f g)

/-- For a closed Cartier boundary the triple puncture is nonempty arbitrarily close to `y`,
even if `y` belongs to the boundary. The overlap neighbourhoods need not themselves be open. -/
theorem punctOn_triple_neBot (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hU : U ∈ 𝓝 y) (hU' : U' ∈ 𝓝 y) (hU'' : U'' ∈ 𝓝 y) :
    (punctOn D y (U ∩ U' ∩ U'')).NeBot := by
  obtain ⟨T, i, hT, hy⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hU') hU'')
  rw [← map_punctOn_incl D (hT.mem_nhds hy) i]
  have := punctOn_neBot hD hc hT hy
  infer_instance

end Frames
section Higgs
variable {κ : Type*} {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {F : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

omit [Fintype ι] in
/-- Restrict the operator estimates at every nearby centre, not just at `y`. -/
theorem HiggsNear.restrict (hF : HiggsNear m n y F) (hS : S ∈ 𝓝 y) (i : S ⊆ U) :
    HiggsNear (restrictMetric i m) (restrictMetric i n) y (F ∘ OffOn.incl i) := by
  constructor
  · have ht : Tendsto (OffOn.incl i) (punctOn D y S) (punctOn D y U) :=
      (map_punctOn_incl D hS i).le
    filter_upwards [ht.eventually hF.hol] with p hp a b
    exact (hp a b).comp (regAt_subtype.mpr regAt_subtype_val)
  have hw : ∀ᶠ z in 𝓝 y, S ∈ 𝓝 z := eventually_eventually_nhds.mpr hS
  filter_upwards [hw, hF.growth] with z hz hg a ε hε
  obtain ⟨C, hc, hb⟩ := hg a ε hε
  rw [← map_punctOn_incl D hz i, eventually_map] at hb
  exact ⟨C, hc, hb⟩

omit [Fintype ι] in
/-- Reflect the estimates and holomorphicity through a neighbourhood inclusion. The local
inverse below is used only near a point of `S`; it need not extend outside `S`. -/
theorem HiggsNear.of_restrict (hS : S ∈ 𝓝 y) (i : S ⊆ U)
    (hF : HiggsNear (restrictMetric i m) (restrictMetric i n) y (F ∘ OffOn.incl i)) :
    HiggsNear m n y F := by
  classical
  have hw : ∀ᶠ z in 𝓝 y, S ∈ 𝓝 z := eventually_eventually_nhds.mpr hS
  constructor
  · rw [← map_punctOn_incl D hS i, eventually_map]
    filter_upwards [((punct_nhds D y).comp (punctOn_val D y S)).eventually hw, hF.hol]
      with p hp hf a b
    let r (q : OffOn D U) : OffOn D S := if h : q.val.val ∈ S then ⟨q.val, h⟩ else p
    have hr : (fun q : OffOn D U ↦ q.val) =ᶠ[𝓝 (OffOn.incl i p)] fun q ↦ (r q).val := by
      filter_upwards [(hol_val_val (OffOn.incl i p)).continuousAt.tendsto.eventually hp] with q hq
      change q.val.val ∈ S at hq
      simp [r, hq]
    have h : HolAt r (OffOn.incl i p) := regAt_subtype.mpr (regAt_subtype_val.congr hr)
    have he : r (OffOn.incl i p) = p := Subtype.ext hr.self_of_nhds.symm
    have hab := hf a b
    rw [← he] at hab
    apply (hab.comp h).congr
    filter_upwards [hr] with q hq
    exact congrArg (fun x ↦ F x (Pi.single a 1) b) (Subtype.ext hq.symm)
  filter_upwards [hw, hF.growth] with z hz hg a ε hε
  obtain ⟨C, hc, hb⟩ := hg a ε hε
  refine ⟨C, hc, ?_⟩
  rw [← map_punctOn_incl D hz i, eventually_map]
  exact hb

theorem weightHiggs_restrict (hF : HiggsNear m n y F) (hD : IsClosed D) (hS : S ∈ 𝓝 y)
    (i : S ⊆ U) (x : weightStalk m y) :
    weightRestrictEquiv n hS i (weightHiggs hD hF x) =
      weightHiggs hD (hF.restrict hS i) (weightRestrictEquiv m hS i x) := by
  rcases x with ⟨_, s, _, rfl⟩
  rfl

variable [Fintype κ] [DecidableEq κ] {V' W' : OffOn D U' → Type*}
  [∀ p, SeminormedAddCommGroup (V' p)] [∀ p, NormedSpace ℂ (V' p)]
  [∀ p, SeminormedAddCommGroup (W' p)] [∀ p, NormedSpace ℂ (W' p)]
  {m' : (p : OffOn D U') → (ι → ℂ) →ₗ[ℂ] V' p}
  {n' : (p : OffOn D U') → (κ → ℂ) →ₗ[ℂ] W' p}
  {G : OffOn D U' → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {A : OffOn D S → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)}
  {B : OffOn D S → (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ)}
  (hD : IsClosed D) (hS : S ∈ 𝓝 y) (i : S ⊆ U) (j : S ⊆ U')
  (hA : IsWeightChange (restrictMetric i m) (restrictMetric j m') y A)
  (hB : IsWeightChange (restrictMetric i n) (restrictMetric j n') y B)
  (hF : HiggsNear m n y F)
  (he : ∀ᶠ p in punctOn D y S, (G (OffOn.incl j p)).comp (A p).toLinearMap =
    (B p).toLinearMap.comp (F (OffOn.incl i p)))

include hD hS hA hB hF he in
/-- The coordinate identity `G A = B F` on the puncture suffices: the estimates for
`G` follow by composing with the inverse change at the source. -/
theorem HiggsNear.of_overlap : HiggsNear m' n' y G := by
  apply HiggsNear.of_restrict hS j
  apply (((hB.higgsNear hD).comp (hF.restrict hS i) hD).comp (hA.symm.higgsNear hD) hD).congr
  filter_upwards [he] with p hp
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun hp ((A p).symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Simultaneous changes of the source and target frame commute with one Higgs coefficient. -/
theorem weightHiggs_overlap :
    (weightHiggs hD (HiggsNear.of_overlap hD hS i j hA hB hF he)).comp
        (weightOverlap hD m m' hS i j hA).toLinearMap =
      (weightOverlap hD n n' hS i j hB).toLinearMap.comp (weightHiggs hD hF) := by
  apply LinearMap.ext
  rintro ⟨_, s, hs, rfl⟩
  apply (weightRestrictEquiv n' hS j).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weightHiggs_restrict,
    weightOverlap_apply]
  apply Subtype.ext
  rw [weightHiggs_apply, IsWeightChange.equiv_apply, IsWeightChange.equiv_apply, weightHiggs_apply]
  exact Germ.coe_eq.mpr (he.mono fun p hp ↦ LinearMap.congr_fun hp (s (OffOn.incl i p)))

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {F₀ : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {G₀ : J → OffOn D U' → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  (h₀ : ∀ k, HiggsNear m n y (F₀ k))

/-- Both bundle frames and a rectangular matrix of differential coordinates may change.
No estimates on the `G₀` side are assumed. -/
theorem weightHiggsTensor_overlap_change (M : Matrix J I (HolOs y))
    (hr : ∀ t, ∀ᶠ p in punctOn D y S, (G₀ t (OffOn.incl j p)).comp (A p).toLinearMap =
      (B p).toLinearMap.comp (higgsCombination (M t) F₀ (OffOn.incl i p))) :
    (weightHiggsTensor (F := G₀) hD (fun t ↦ HiggsNear.of_overlap hD hS i j hA hB
        (HiggsNear.combination h₀ (M t)) (hr t))).comp (weightOverlap hD m m' hS i j hA).toLinearMap =
      (TensorProduct.map (weightOverlap hD n n' hS i j hB).toLinearMap M.mulVecLin).comp
        (weightHiggsTensor hD h₀) := by
  apply LinearMap.ext
  intro x
  apply (TensorProduct.piScalarRight (HolOs y) (HolOs y) _ J).injective
  funext t
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, LinearMap.comp_apply,
    weightHiggsTensor_component, LinearMap.comp_apply, piScalarRight_rTensor_apply,
    piScalarRight_lTensor_mulVecLin]
  have h := LinearMap.congr_fun (weightHiggs_overlap (G := G₀ t) hD hS i j hA hB
    (HiggsNear.combination h₀ (M t)) (hr t)) x
  rw [weightHiggs_combination] at h
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    weightHiggsTensor_component] using h

/-- In a single log cotangent module the coframe change cancels, leaving `B ⊗ id`. -/
theorem weightHiggsTensor_overlap_coframe {Ω : Type*} [AddCommGroup Ω] [Module (HolOs y) Ω]
    (eI : (I → HolOs y) ≃ₗ[HolOs y] Ω) (eJ : (J → HolOs y) ≃ₗ[HolOs y] Ω)
    (hr : ∀ t, ∀ᶠ p in punctOn D y S, (G₀ t (OffOn.incl j p)).comp (A p).toLinearMap =
      (B p).toLinearMap.comp (higgsCombination (higgsCoframeMatrix eI eJ t) F₀ (OffOn.incl i p))) :
    (eJ.toLinearMap.lTensor _).comp
        ((weightHiggsTensor (F := G₀) hD (fun t ↦ HiggsNear.of_overlap hD hS i j hA hB
          (HiggsNear.combination h₀ (higgsCoframeMatrix eI eJ t)) (hr t))).comp
            (weightOverlap hD m m' hS i j hA).toLinearMap) =
      ((weightOverlap hD n n' hS i j hB).toLinearMap.rTensor Ω).comp
        ((eI.toLinearMap.lTensor _).comp (weightHiggsTensor hD h₀)) := by
  rw [weightHiggsTensor_overlap_change (G₀ := G₀) hD hS i j hA hB h₀
      (higgsCoframeMatrix eI eJ) hr,
    ← LinearMap.comp_assoc, LinearMap.lTensor_comp_map, higgsCoframeMatrix_spec,
    ← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor]

end Higgs

#print axioms weightHiggsTensor_overlap_change
#print axioms weightHiggsTensor_overlap_coframe
#print axioms HiggsNear.of_restrict
#print axioms HiggsNear.of_overlap
#print axioms weightHiggs_overlap
#print axioms IsWeightChange.equiv_restrict
#print axioms weightOverlap_rep
#print axioms weightOverlap_restrict
#print axioms weightOverlap_symm
#print axioms weightOverlap_trans
#print axioms weightOverlap_cocycle
#print axioms weightFrameChange_cocycle
#print axioms weightFrameOverlap_cocycle
#print axioms punctOn_triple_neBot
end Positive.Active.Deng
end

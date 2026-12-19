import DengActiveMono
import DengLogFrameVB

/-! # The image of the active log tensor map

Split a full-boundary tensor into rows using the coefficient basis. Each row is a
logarithmic differential to which the one-form image criterion applies. All entries
are holomorphic germs: taking their values at the point would lose divisibility.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct Classical

namespace Positive.Active.Deng.BlockRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 420000

section Rows
variable {R W M N ι κ : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Only the finitely many rows in the support have to be lifted, even for an
    infinite coefficient basis. -/
private theorem mem_range_lTensor_iff_rows (B : Basis ι R W) (f : M →ₗ[R] N)
    (v : W ⊗[R] N) :
    v ∈ LinearMap.range (f.lTensor W) ↔
      ∀ i, TensorProduct.equivFinsuppOfBasisLeft B v i ∈ LinearMap.range f := by
  constructor
  · rintro ⟨u, rfl⟩ i
    refine ⟨TensorProduct.equivFinsuppOfBasisLeft B u i, ?_⟩
    induction u using TensorProduct.inductionOn with
    | tmul w m =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        map_smul]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  · intro h
    have e := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply v
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at e
    rw [← e, Finsupp.sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨u, hu⟩ := h i
    exact ⟨B i ⊗ₜ[R] u, by rw [LinearMap.lTensor_tmul, hu]⟩

private theorem tensor_row_repr (B : Basis ι R W) (C : Basis κ R N) (v : W ⊗[R] N)
    (i : ι) (k : κ) :
    C.repr (TensorProduct.equivFinsuppOfBasisLeft B v i) k =
      (B.tensorProduct C).repr v (i, k) := by
  induction v using TensorProduct.inductionOn with
  | tmul w n =>
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul, Finsupp.smul_apply,
      Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

end Rows

variable {Y : SchFT ℂ} {D E : Set Y.X} {x : Y.ratPt} {n t : ℕ}
    {z : Fin n → Y.X.Os x.val.support} {ι : Type*}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "φ" => Y.π.anHolMap cxPt
local notation "ΩE" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)

/-- The coordinates underlying `logEntry`, before `fibreEval`. Exactly the
    ordinary axes impose a divisibility condition on each coefficient row. -/
theorem activeTensor_mem_range_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E x.val.support z) (P : ModSh.{0,0,0} (𝓐))
    (B : Basis ι ((𝓐) x) (P x)) (v : (P.tensor (ΩE)) x) :
    v ∈ LinearMap.range (activeTensor s P x) ↔
      ∀ i, ∀ k ∈ ordinaryAxes D x.val.support z,
        (φ) x (z k) ∣ (B.tensorProduct (logCoframe hE c)).repr v (i, k) := by
  rw [activeTensor_stalk, mem_range_lTensor_iff_rows B]
  refine forall_congr' fun i ↦ ?_
  rw [activeToFull_mem_range_iff s hD hE c]
  simp only [tensor_row_repr]

/-- To test a full-boundary arrow, check just the columns of a source basis. -/
theorem range_le_activeTensor_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E x.val.support z) (P : ModSh.{0,0,0} (𝓐))
    (B : Basis ι ((𝓐) x) (P x)) {W J : Type*} [AddCommGroup W] [Module ((𝓐) x) W]
    (G : Basis J ((𝓐) x) W) (f : W →ₗ[(𝓐) x] (P.tensor (ΩE)) x) :
    LinearMap.range f ≤ LinearMap.range (activeTensor s P x) ↔
      ∀ j i, ∀ k ∈ ordinaryAxes D x.val.support z,
        (φ) x (z k) ∣ (B.tensorProduct (logCoframe hE c)).repr (f (G j)) (i, k) := by
  rw [LinearMap.range_eq_map, ← G.span_eq, Submodule.map_le_iff_le_comap,
    Submodule.span_le, Set.range_subset_iff]
  exact forall_congr' fun j ↦ activeTensor_mem_range_iff s hD hE c P B (f (G j))

/-- For an actual synthesized column, the test reads directly on the germs of
    its scalar functions, with no assumption on their values at the centre. -/
theorem logColumn_mem_activeTensor_range_iff (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (c : IsLogChart Y.π E x.val.support z) (P : ModSh.{0,0,0} (𝓐))
    (B : Basis (Fin t) ((𝓐) x) (P x)) (w : Fin n → Y.X.Raw) (v : Fin t → P.Raw)
    (a : Fin t → Fin n → Y.ratPt → ℂ) (hw : ∀ k, w k x.val.support = z k)
    (hv : ∀ i, B i = v i x) :
    logColumn hE w v a x ∈ LinearMap.range (activeTensor s P x) ↔
      ∀ i, ∀ k ∈ ordinaryAxes D x.val.support z, (φ) x (z k) ∣ HolSheaf.germ (a i k) x := by
  rw [activeTensor_mem_range_iff s hD hE c P B]
  simp only [logColumn_repr hE w v a c hw B hv]

#print axioms activeTensor_mem_range_iff
#print axioms range_le_activeTensor_iff
#print axioms logColumn_mem_activeTensor_range_iff

end Positive.Active.Deng.BlockRead

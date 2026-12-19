import DengActiveLift
import DengVBAlgebraize
import DengArrowTransfer

/-! # Changing the boundary in analytic Higgs iterates

Use the glued arrows on the actual flag blocks. As in `Chain.κ`, the tensor unit
is retained in degree zero, the newest differential is on the left, and the
outgoing arrow at the bottom is zero. The comparison is on sheaves, not fibres.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000

namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks
variable {Y : SchFT ℂ} {D E : Set Y.X} {l : ℕ}
local notation "𝓐" => HolSheaf Y.ratPt
local notation "ΩD" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)
local notation "ΩE" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)

/-- Right-associated powers of the analytified logarithmic cotangent sheaf. -/
def logPower (D : Set Y.X) : ℕ → ModSh.{0,0,0} 𝓐
  | 0 => (𝓐).self
  | k+1 => ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π D)).tensor (logPower D k)

theorem logPower_vb (hD : SNC Y.π D) (k : ℕ) : (logPower D k).VB := by
  induction k with
  | zero => exact (𝓐).vb_self
  | succ k ih => exact (logPull_vb hD).tensor ih

/-- Enlarge the boundary in every differential factor, leaving the unit fixed. -/
def activePower (s : D ⊆ E) : (k : ℕ) → (logPower D k).Hom (logPower E k)
  | 0 => .id (𝓐).self
  | k+1 => (activeToFull s).tensor (activePower s k)

def activeTensorPow (s : D ⊆ E) (P : ModSh.{0,0,0} 𝓐) (k : ℕ) :
    (P.tensor (logPower D k)).Hom (P.tensor (logPower E k)) :=
  (ModSh.Hom.id P).tensor (activePower s k)

variable (s : D ⊆ E)

theorem activePower_injective (hD : SNC Y.π D) (hE : SNC Y.π E) (k : ℕ) (x : Y.ratPt) :
    Function.Injective (activePower s k x) := by
  induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih =>
    let := (logPull_vb hE x).free
    let := (logPower_vb hD k x).free
    exact TensorProduct.map_injective_of_flat_flat (activeToFull s x) (activePower s k x)
      (activeToFull_injective s hD hE x) ih

theorem activeTensorPow_injective (hD : SNC Y.π D) (hE : SNC Y.π E)
    (P : ModSh.{0,0,0} 𝓐) (hP : P.VB) (k : ℕ) (x : Y.ratPt) :
    Function.Injective (activeTensorPow s P k x) := by
  let := (hP x).free
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := P x) (activePower s k x)
    (activePower_injective s hD hE k x)

/-- After reassociation, the first pair of factors is changed by `activeTensor`
and the remaining factors by the preceding power. -/
theorem activeTensorPow_succ (P : ModSh.{0,0,0} 𝓐) (k : ℕ) :
    (activeTensorPow s P (k+1)).comp (P.tensorAssoc (ΩD) (logPower D k)).toHom =
      (P.tensorAssoc (ΩE) (logPower E k)).toHom.comp
        ((activeTensor s P).tensor (activePower s k)) := by
  apply ModSh.Hom.tensor_ext
  intro x w z
  change P x ⊗[(𝓐) x] (ΩD) x at w
  induction w with
  | tmul u v => rfl
  | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]

/-- Stop at the bottom, using exactly the predecessor from `outgoing`. -/
def iterIndex (j : Fin (l+2)) : ℕ → Fin (l+2)
  | 0 => j
  | k+1 => prev (iterIndex j k)

theorem iterIndex_val (j : Fin (l+2)) (k : ℕ) : (iterIndex j k).val = j.val - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterIndex, prev_val, ih, Nat.sub_sub]

variable {T : AnalyticFlag Y l} {L : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {j : Fin (l+2)}

/-- Apply the outgoing map to the coefficient block, retaining all earlier forms. -/
def arrowStep (θ : T.Arrows D) (j : Fin (l+2)) (k : ℕ) :
    ((T.block j).tensor (logPower D k)).Hom ((T.block (prev j)).tensor (logPower D (k+1))) :=
  ((T.block (prev j)).tensorAssoc (ΩD) (logPower D k)).toHom.comp
    ((outgoing T.block (fun r ↦ (θ r).glue) j).tensor (.id (logPower D k)))

/-- Iteration from any block and any initial map, in particular the marked last line. -/
def arrowIterate (θ : T.Arrows D) (i : L.Hom (T.block j)) :
    (k : ℕ) → L.Hom ((T.block (iterIndex j k)).tensor (logPower D k))
  | 0 => (T.block j).tensorRid.symm.toHom.comp i
  | k+1 => (arrowStep θ (iterIndex j k) k).comp (arrowIterate θ i k)

section Squares
variable {δ : T.Arrows D} {θ : T.Arrows E}
  (h : ∀ r : Fin (l+1), (activeTensor s (T.block r.castSucc)).comp (δ r).glue = (θ r).glue)
include h

theorem outgoing_active (j : Fin (l+2)) :
    (activeTensor s (T.block (prev j))).comp (outgoing T.block (fun r ↦ (δ r).glue) j) =
      outgoing T.block (fun r ↦ (θ r).glue) j := by
  induction j using Fin.cases with
  | zero =>
    refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun _ ↦ ?_)
    exact map_zero (activeTensor s (T.block 0) x)
  | succ r => exact h r

theorem arrowStep_active (j : Fin (l+2)) (k : ℕ) :
    (activeTensorPow s (T.block (prev j)) (k+1)).comp (arrowStep δ j k) =
      (arrowStep θ j k).comp (activeTensorPow s (T.block j) k) := by
  unfold arrowStep
  rw [← ModSh.Hom.comp_assoc, activeTensorPow_succ, ModSh.Hom.comp_assoc,
    ← ModSh.Hom.tensor_comp, outgoing_active s h, ModSh.Hom.comp_id,
    activeTensorPow, ModSh.Hom.comp_assoc, ← ModSh.Hom.tensor_comp,
    ModSh.Hom.comp_id, ModSh.Hom.id_comp]

/-- Only the degree-one squares are needed. No SNC or freeness is used here. -/
theorem arrowIterate_active (i : L.Hom (T.block j)) (k : ℕ) :
    (activeTensorPow s (T.block (iterIndex j k)) k).comp (arrowIterate δ i k) =
      arrowIterate θ i k := by
  induction k with
  | zero =>
    change ((ModSh.Hom.id (T.block j)).tensor (.id (𝓐).self)).comp
      ((T.block j).tensorRid.symm.toHom.comp i) = (T.block j).tensorRid.symm.toHom.comp i
    rw [ModSh.Hom.tensor_id, ModSh.Hom.id_comp]
  | succ k ih =>
    change (activeTensorPow s (T.block (prev (iterIndex j k))) (k+1)).comp
      ((arrowStep δ (iterIndex j k) k).comp (arrowIterate δ i k)) =
        (arrowStep θ (iterIndex j k) k).comp (arrowIterate θ i k)
    rw [← ModSh.Hom.comp_assoc, arrowStep_active s h, ModSh.Hom.comp_assoc, ih]
end Squares

private theorem blockVB (T : AnalyticFlag Y l) (j : Fin (l+2)) : (T.block j).VB := by
  refine Fin.lastCases (motive := fun r ↦ (T.block r).VB) ?_ T.block_vb j
  rw [T.block_last]
  exact T.step_vb _

/-- Iteration cannot go past the bottom, even when started below the top. -/
theorem arrowIterate_above (θ : T.Arrows D) (i : L.Hom (T.block j)) {k : ℕ}
    (hk : j.val < k) : arrowIterate θ i k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have hj : iterIndex j k = 0 := Fin.ext (by rw [iterIndex_val, Fin.val_zero]; omega)
    have ho : outgoing T.block (fun r ↦ (θ r).glue) (iterIndex j k) = 0 := by
      rw [hj]; rfl
    rw [arrowIterate, arrowStep, ho]
    apply ModSh.Hom.ext
    funext x
    simp

theorem arrowIterate_zero_ne (θ : T.Arrows D) (i : L.Hom (T.block j)) (hi : i ≠ 0) :
    arrowIterate θ i 0 ≠ 0 := by
  intro h
  apply hi
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦ ?_)
  apply ((T.block j).tensorRid.symm x).injective
  rw [ModSh.Hom.zero_stalk, LinearMap.zero_apply, map_zero]
  exact congrArg (fun w ↦ w.stalk x v) h

namespace ActiveLift
variable {θ : T.Arrows E}
  (a : ∀ r : Fin (l+1), ActiveLift (Y := Y) (B := T.block r.castSucc)
    (P := T.block r.succ) s (θ r))

/-- The smaller arrows are read from the given lifts, not chosen again. -/
def smallArrows : T.Arrows D := fun r ↦ (a r).small

theorem iterate (i : L.Hom (T.block j)) (k : ℕ) :
    (activeTensorPow s (T.block (iterIndex j k)) k).comp (arrowIterate (smallArrows s a) i k) =
      arrowIterate θ i k :=
  arrowIterate_active s (δ := smallArrows s a) (θ := θ) (fun r ↦ (a r).lift) i k

include a in
theorem iterate_range (i : L.Hom (T.block j)) (k : ℕ) :
    (arrowIterate θ i k).range ≤ (activeTensorPow s (T.block (iterIndex j k)) k).range := by
  apply ((arrowIterate θ i k).range_le_iff _).mpr
  exact fun x u ↦ ⟨_, congrArg (fun w ↦ w.stalk x u) (iterate s a i k)⟩

/-- The kernels are equal as analytic subsheaves of the original source. -/
theorem iterate_ker (hD : SNC Y.π D) (hE : SNC Y.π E) (i : L.Hom (T.block j)) (k : ℕ) :
    (arrowIterate (smallArrows s a) i k).ker = (arrowIterate θ i k).ker := by
  rw [← iterate s a i k]
  apply ModSh.Sub.ext
  funext x
  apply Submodule.ext
  intro u
  rw [ModSh.Hom.ker_stalk, ModSh.Hom.ker_stalk, LinearMap.mem_ker, LinearMap.mem_ker,
    ModSh.Hom.comp_stalk, LinearMap.comp_apply]
  exact (map_eq_zero_iff _ (activeTensorPow_injective s hD hE _ (blockVB T _) k x)).symm

theorem iterate_eq_zero_iff (hD : SNC Y.π D) (hE : SNC Y.π E) (i : L.Hom (T.block j)) (k : ℕ) :
    arrowIterate (smallArrows s a) i k = 0 ↔ arrowIterate θ i k = 0 := by
  have h := congrArg (fun K ↦ (ModSh.Hom.id L).range ≤ K) (iterate_ker s a hD hE i k)
  simpa only [ModSh.Hom.range_le_ker_iff, ModSh.Hom.comp_id] using Iff.of_eq h

/-- Compute a common last nonzero order from the original input map, without
postulating a nonzero higher iterate or a distinguished order. -/
theorem exists_common_last (hD : SNC Y.π D) (hE : SNC Y.π E) (i : L.Hom (T.block j)) (hi : i ≠ 0) :
    ∃ k ≤ j.val, arrowIterate (smallArrows s a) i k ≠ 0 ∧ arrowIterate θ i k ≠ 0 ∧
      ∀ n, k < n → arrowIterate (smallArrows s a) i n = 0 ∧ arrowIterate θ i n = 0 := by
  classical
  let Q := fun k ↦ arrowIterate θ i k ≠ 0
  have hn : Q (Nat.findGreatest Q j.val) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show Q 0 from arrowIterate_zero_ne θ i hi)
  refine ⟨Nat.findGreatest Q j.val, Nat.findGreatest_le _,
    (iterate_eq_zero_iff s a hD hE i _).not.mpr hn, hn, ?_⟩
  intro n hk
  have hz : arrowIterate θ i n = 0 := by
    by_cases h : n ≤ j.val
    · exact not_ne_iff.mp (Nat.findGreatest_is_greatest hk h)
    exact arrowIterate_above θ i (not_le.mp h)
  exact ⟨(iterate_eq_zero_iff s a hD hE i n).mpr hz, hz⟩

end ActiveLift

#print axioms logPower_vb
#print axioms activePower_injective
#print axioms activeTensorPow_injective
#print axioms activeTensorPow_succ
#print axioms arrowStep_active
#print axioms arrowIterate_active
#print axioms arrowIterate_above
#print axioms ActiveLift.iterate
#print axioms ActiveLift.iterate_range
#print axioms ActiveLift.iterate_ker
#print axioms ActiveLift.iterate_eq_zero_iff
#print axioms ActiveLift.exists_common_last

end Positive.Active.Deng.BlockRead
end

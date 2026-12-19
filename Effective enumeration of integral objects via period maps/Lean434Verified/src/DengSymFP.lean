import DengKernelGeneration
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! # Presentations of symmetric powers of module sheaves

For a presentation `G --f--> F --g--> K`, use words in the basis of `F`.
The relations identify permutations and coequalize the two maps from `F ⊕ G`
induced by `(x,z) ↦ x + f z` and `(x,z) ↦ x`, applied in all slots at once.
This describes the actual kernel without assuming that `K` is locally free.
-/
noncomputable section
open Module Function
open scoped TensorProduct
open OAI.NumberTheory.Transcendence
namespace Positive.Active.Deng.KernelSym
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- Permutation relations and relations induced by an input presentation. -/
abbrev SymRel (ι κ : Type) (d : ℕ) :=
  (Equiv.Perm (Fin d) × (Fin d → ι)) ⊕ (Fin d → ι ⊕ κ)

section Linear
variable {A V W ι κ : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] {d : ℕ}

/-- Ordered tensor words, with values in the free module on generator tuples. -/
private def word (A ι : Type) [CommRing A] (d : ℕ) :
    MultilinearMap A (fun _ : Fin d => ι →₀ A) ((Fin d → ι) →₀ A) := by
  classical
  exact (PiTensorProduct.ofFinsuppEquiv' (R := A) (κ := fun _ : Fin d => ι)).toLinearMap.compMultilinearMap
    (PiTensorProduct.tprod A)

private theorem word_coeff (v : Fin d → ι →₀ A) (j : Fin d → ι) :
    word A ι d v j = ∏ i, v i (j i) := by
  classical
  exact PiTensorProduct.ofFinsuppEquiv'_apply_apply (κ := fun _ : Fin d => ι) v j

private theorem word_single (A : Type) [CommRing A] (j : Fin d → ι) :
    word A ι d (fun i => Finsupp.single (j i) 1) = Finsupp.single j 1 := by
  classical
  simpa only [Finset.prod_const_one] using!
    PiTensorProduct.ofFinsuppEquiv'_tprod_single (κ := fun _ : Fin d => ι) j (fun _ => (1 : A))

private theorem free_multi_ext {H H' : MultilinearMap A (fun _ : Fin d => ι →₀ A) W}
    (h : ∀ j : Fin d → ι, H (fun i => Finsupp.single (j i) 1) =
      H' (fun i => Finsupp.single (j i) 1)) : H = H' :=
  MultilinearMap.ext_of_span_eq_top (γ := fun _ => ι)
    (g := fun {_} i => Finsupp.single i (1 : A)) (fun _ => QC.span_generators) h

private def symCover (g : (ι →₀ A) →ₗ[A] V) (d : ℕ) :
    ((Fin d → ι) →₀ A) →ₗ[A] Sym[A]^d V :=
  Finsupp.linearCombination A (fun j => SymmetricPower.tprod A
    (fun i => g (Finsupp.single (j i) 1)))

private theorem symCover_word (g : (ι →₀ A) →ₗ[A] V) (v : Fin d → ι →₀ A) :
    symCover g d (word A ι d v) = SymmetricPower.tprod A (g ∘ v) := by
  have h : (symCover g d).compMultilinearMap (word A ι d) =
      (SymmetricPower.tprod A).compLinearMap (fun _ : Fin d => g) := by
    apply free_multi_ext
    intro j
    simp only [LinearMap.compMultilinearMap_apply, word_single, symCover,
      Finsupp.linearCombination_single, one_smul, MultilinearMap.compLinearMap_apply]
  exact DFunLike.congr_fun h v

private theorem symCover_surjective {g : (ι →₀ A) →ₗ[A] V} (hg : Surjective g) (d : ℕ) :
    Surjective (symCover g d) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← SymmetricPower.span_tprod_eq_top A (Fin d) V]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  choose w hw using fun i => hg (v i)
  exact ⟨word A ι d w, (symCover_word g w).trans (congrArg _ (funext hw))⟩

/-- Columns of the pair of maps out of the free module on `ι ⊕ κ` (use `f = 0`
for the second map). -/
private def col (f : (κ →₀ A) →ₗ[A] (ι →₀ A)) : ι ⊕ κ → ι →₀ A :=
  Sum.elim (fun i => Finsupp.single i 1) (fun k => f (Finsupp.single k 1))

private def rel (f : (κ →₀ A) →ₗ[A] (ι →₀ A)) (d : ℕ) :
    SymRel ι κ d → (Fin d → ι) →₀ A
  | .inl (σ, j) => Finsupp.single (j ∘ σ) 1 - Finsupp.single j 1
  | .inr j => word A ι d (col f ∘ j) - word A ι d (col (0 : (κ →₀ A) →ₗ[A] (ι →₀ A)) ∘ j)

private theorem col_sum (f : (κ →₀ A) →ₗ[A] (ι →₀ A)) (x : ι →₀ A) (z : κ →₀ A) :
    Finsupp.linearCombination A (col f)
      (Finsupp.lmapDomain A A Sum.inl x + Finsupp.lmapDomain A A Sum.inr z) = x + f z := by
  let l := Finsupp.linearCombination A (col f)
  have hl : l.comp (Finsupp.lmapDomain A A Sum.inl) = LinearMap.id :=
    QC.free_ext fun i => by simp [l, col]
  have hr : l.comp (Finsupp.lmapDomain A A Sum.inr) = f :=
    QC.free_ext fun k => by simp [l, col]
  rw [map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr z)

/-- Testing the two maps on basis tuples suffices for independence of all lifts. -/
private theorem agrees_on_fibers {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} {g : (ι →₀ A) →ₗ[A] V}
    (he : Function.Exact f g) (H : MultilinearMap A (fun _ : Fin d => ι →₀ A) W)
    (hc : ∀ j : Fin d → ι ⊕ κ,
      H (col f ∘ j) = H (col (0 : (κ →₀ A) →ₗ[A] (ι →₀ A)) ∘ j))
    (x y : Fin d → ι →₀ A) (hxy : g ∘ x = g ∘ y) : H x = H y := by
  let l := fun u : (κ →₀ A) →ₗ[A] (ι →₀ A) => Finsupp.linearCombination A (col u)
  have h : H.compLinearMap (fun _ => l f) = H.compLinearMap (fun _ => l 0) := by
    apply free_multi_ext
    intro j
    simp only [MultilinearMap.compLinearMap_apply, l, Finsupp.linearCombination_single, one_smul]
    exact hc j
  choose z hz using fun i => (he (x i - y i)).mp (by
    rw [map_sub, sub_eq_zero]; exact congrFun hxy i)
  have hh := DFunLike.congr_fun h (fun i => Finsupp.lmapDomain A A Sum.inl (y i) +
    Finsupp.lmapDomain A A Sum.inr (z i))
  simpa only [MultilinearMap.compLinearMap_apply, l, col_sum, hz, add_sub_cancel,
    LinearMap.zero_apply, add_zero] using hh

/-- A symmetric multilinear map constant on fibers of a surjection descends
without requiring any linear splitting of that surjection. -/
private theorem lift_of_fibers {g : (ι →₀ A) →ₗ[A] V} (hg : Surjective g)
    (H : MultilinearMap A (fun _ : Fin d => ι →₀ A) W)
    (hfib : ∀ x y, g ∘ x = g ∘ y → H x = H y)
    (hsym : ∀ (σ : Equiv.Perm (Fin d)) x, H (x ∘ σ) = H x) :
    ∃ l : Sym[A]^d V →ₗ[A] W, ∀ x, l (SymmetricPower.tprod A (g ∘ x)) = H x := by
  obtain ⟨s, hs⟩ := hg.hasRightInverse
  have hrep (v : Fin d → V) : g ∘ (s ∘ v) = v := funext fun i => hs (v i)
  let h : MultilinearMap A (fun _ : Fin d => V) W := {
    toFun := fun v => H (s ∘ v)
    map_update_add' := by
      intro _ v i a b
      rw [comp_update, comp_update, comp_update, ← H.map_update_add]
      apply hfib
      rw [comp_update, comp_update, map_add, hs a, hs b, hs]
    map_update_smul' := by
      intro _ v i c a
      rw [comp_update, comp_update, ← H.map_update_smul]
      apply hfib
      rw [comp_update, comp_update, map_smul, hs a, hs] }
  have hsym' (σ : Equiv.Perm (Fin d)) (v : Fin d → V) : h (v ∘ σ) = h v :=
    hsym σ (s ∘ v)
  refine ⟨Integrable.symmetricLift h hsym', fun x => ?_⟩
  rw [Integrable.symmetricLift_tprod]
  exact hfib _ _ (hrep (g ∘ x))

/-- A linear map killing the proposed relations factors through the symmetric power. -/
private theorem factor_cover {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} {g : (ι →₀ A) →ₗ[A] V}
    (hg : Surjective g) (he : Function.Exact f g) (q : ((Fin d → ι) →₀ A) →ₗ[A] W)
    (hq : ∀ r, q (rel f d r) = 0) : ∃ l : Sym[A]^d V →ₗ[A] W, l.comp (symCover g d) = q := by
  let H := q.compMultilinearMap (word A ι d)
  have hsym (σ : Equiv.Perm (Fin d)) : H.domDomCongr σ = H := by
    apply free_multi_ext
    intro j
    change q (word A ι d (fun i => Finsupp.single ((j ∘ σ) i) 1)) =
      q (word A ι d (fun i => Finsupp.single (j i) 1))
    rw [word_single, word_single, ← sub_eq_zero, ← map_sub]
    exact hq (.inl (σ,j))
  have hcol (j : Fin d → ι ⊕ κ) :
      H (col f ∘ j) = H (col (0 : (κ →₀ A) →ₗ[A] (ι →₀ A)) ∘ j) := by
    simp only [H, LinearMap.compMultilinearMap_apply]
    rw [← sub_eq_zero, ← map_sub]
    exact hq (.inr j)
  obtain ⟨l, hl⟩ := lift_of_fibers hg H (agrees_on_fibers he H hcol)
    (fun σ x => DFunLike.congr_fun (hsym σ) x)
  refine ⟨l, QC.free_ext fun j => ?_⟩
  rw [LinearMap.comp_apply, ← word_single A j, symCover_word]
  exact hl _

private theorem symCover_rel {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} {g : (ι →₀ A) →ₗ[A] V}
    (he : Function.Exact f g) (r : SymRel ι κ d) : symCover g d (rel f d r) = 0 := by
  rcases r with ⟨σ,j⟩ | j
  · simp only [rel, map_sub, symCover, Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    exact SymmetricPower.tprod_equiv σ (fun i => g (Finsupp.single (j i) 1))
  · rw [rel, map_sub, symCover_word, symCover_word, sub_eq_zero]
    apply congrArg (SymmetricPower.tprod A)
    funext i
    simp only [Function.comp_apply]
    cases j i with
    | inl a => rfl
    | inr k => exact (he.apply_apply_eq_zero _).trans (map_zero g).symm

private theorem symCover_exact {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} {g : (ι →₀ A) →ₗ[A] V}
    (hg : Surjective g) (he : Function.Exact f g) (d : ℕ) :
    Function.Exact (Finsupp.linearCombination A (rel f d)) (symCover g d) := by
  let P := LinearMap.range (Finsupp.linearCombination A (rel f d))
  have hP (r) : rel f d r ∈ P := by
    dsimp [P]
    rw [Finsupp.range_linearCombination]
    exact Submodule.subset_span ⟨r, rfl⟩
  obtain ⟨l, hl⟩ := factor_cover hg he P.mkQ (fun r =>
    (Submodule.Quotient.mk_eq_zero P).mpr (hP r))
  have hker : P ≤ LinearMap.ker (symCover g d) := by
    dsimp [P]
    rw [Finsupp.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact symCover_rel he r
  intro x
  change symCover g d x = 0 ↔ x ∈ P
  refine ⟨fun hx => ?_, fun hx => hker hx⟩
  rw [← P.ker_mkQ, LinearMap.mem_ker, ← hl, LinearMap.comp_apply, hx, map_zero]

end Linear

section Sheaf
open Filter Topology
variable {Y : Type} [TopologicalSpace Y] {R : RingSh.{0,0} (TopSite Y)}
    {K : ModSh.{0,0,0} R} {ι κ : Type} {U : Set Y} {x : Y} {d : ℕ}

/-- Regular ordered products, even for an infinite presentation: on a common
neighborhood their support lies in the product of the supports at `x`. -/
private theorem regAt_word {v : Fin d → ∀ y, ι →₀ R y}
    (hv : ∀ i, (R.free ι).RegAt x (v i)) :
    (R.free (Fin d → ι)).RegAt x (fun y => word (R y) ι d (fun i => v i y)) := by
  classical
  refine RingSh.free_regAt_iff.mpr ⟨fun j => ?_, Fintype.piFinset (fun i => (v i x).support), ?_⟩
  · simp only [word_coeff]
    have h := (R.sheets.regAtSubring x).prod_mem (t := Finset.univ)
      (f := fun i y => v i y (j i)) (fun i _ => (RingSh.free_regAt_iff.mp (hv i)).1 (j i))
    change R.RegAt x (∏ i, fun y => v i y (j i)) at h
    have hp : (∏ i, fun y => v i y (j i)) = (fun y => ∏ i, v i y (j i)) :=
      funext fun y => Finset.prod_apply y Finset.univ (fun i y => v i y (j i))
    rw [hp] at h
    exact h
  · have hs := eventually_all.mpr fun i => RingSh.free_eventually_support (hv i)
    filter_upwards [hs] with y hy
    intro j hj
    apply Fintype.mem_piFinset.mpr
    intro i
    apply hy i
    rw [Finsupp.mem_support_iff]
    intro hz
    rw [Finsupp.mem_support_iff, word_coeff] at hj
    exact hj (Finset.prod_eq_zero (Finset.mem_univ i) hz)

private theorem regOn_rel {f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)}
    (hf : (R.free κ).HomRegOn (R.free ι) U f) (r : SymRel ι κ d) :
    (R.free (Fin d → ι)).RegOn U (fun y => rel (f y) d r) := by
  intro x hx
  rcases r with ⟨σ,j⟩ | j
  · exact (R.free_regAt_single_one x (j ∘ σ)).sub (R.free_regAt_single_one x j)
  · have hc (a : ι ⊕ κ) : (R.free ι).RegAt x (fun y => col (f y) a) := by
      cases a with
      | inl i => exact R.free_regAt_single_one x i
      | inr k => exact hf.column k hx
    have hz (a : ι ⊕ κ) : (R.free ι).RegAt x
        (fun y => col (0 : (κ →₀ R y) →ₗ[R y] (ι →₀ R y)) a) := by
      cases a with
      | inl i => exact R.free_regAt_single_one x i
      | inr k => exact (R.free ι).regAt_zero x
    exact (regAt_word fun i => hc (j i)).sub (regAt_word fun i => hz (j i))

private theorem homRegOn_symCover {g : ∀ y, (ι →₀ R y) →ₗ[R y] K y}
    (hg : (R.free ι).HomRegOn K U g) (d : ℕ) :
    (R.free (Fin d → ι)).HomRegOn (symSheaf K d) U (fun y => symCover (g y) d) := by
  let b : ∀ y, (Fin d → ι) → (symSheaf K d) y := fun y j =>
    SymmetricPower.tprod (R y) (fun i => g y (Finsupp.single (j i) 1))
  have hb (j : Fin d → ι) : (symSheaf K d).RegOn U (fun y => b y j) := by
    intro x hx
    exact (quotient K d).regAt (v := fun i y => g y (Finsupp.single (j i) 1))
      (fun i => hg.column (j i) hx)
  exact ModSh.homRegOn_linearCombination (M := symSheaf K d) (s := b) hb

/-- The original generating set gives a generating set on the very same open. -/
theorem symSheaf_genOn (hK : K.GenOn U ι) (d : ℕ) :
    (symSheaf K d).GenOn U (Fin d → ι) := by
  obtain ⟨g, hg, hs⟩ := hK
  exact ⟨_, homRegOn_symCover hg d, fun y hy => symCover_surjective (hs y hy) d⟩

/-- Explicit local presentation, with no restrictions on either index set. -/
theorem symSheaf_presOn (hK : K.PresOn U ι κ) (d : ℕ) :
    (symSheaf K d).PresOn U (Fin d → ι) (SymRel ι κ d) := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := hK
  exact ⟨_, fun y => Finsupp.linearCombination (R y) (rel (f y) d),
    homRegOn_symCover hg d, ModSh.homRegOn_linearCombination (regOn_rel hf),
    fun y hy => symCover_surjective (hs y hy) d,
    fun y hy => symCover_exact (hs y hy) (he y hy) d⟩

theorem symSheaf_qc (hK : K.QC) (d : ℕ) : (symSheaf K d).QC := by
  intro x
  obtain ⟨ι, κ, U, hU, h⟩ := hK x
  exact ⟨_, _, U, hU, symSheaf_presOn h d⟩

theorem symSheaf_ft (hK : K.FT) (d : ℕ) : (symSheaf K d).FT := by
  intro x
  obtain ⟨ι, hι, U, hU, h⟩ := hK x
  exact ⟨Fin d → ι, inferInstance, U, hU, symSheaf_genOn h d⟩

theorem symSheaf_fpAt (hK : K.FPAt x) (d : ℕ) : (symSheaf K d).FPAt x := by
  obtain ⟨ι, κ, hι, hκ, U, hU, h⟩ := hK
  exact ⟨Fin d → ι, SymRel ι κ d, inferInstance, inferInstance, U, hU, symSheaf_presOn h d⟩

/-- Symmetric powers preserve finite presentation over any ringed space. -/
theorem symSheaf_fp (hK : K.FP) (d : ℕ) : (symSheaf K d).FP :=
  fun x => symSheaf_fpAt (hK x) d

end Sheaf
end Positive.Active.Deng.KernelSym

#print axioms Positive.Active.Deng.KernelSym.symSheaf_presOn
#print axioms Positive.Active.Deng.KernelSym.symSheaf_qc
#print axioms Positive.Active.Deng.KernelSym.symSheaf_ft
#print axioms Positive.Active.Deng.KernelSym.symSheaf_fp

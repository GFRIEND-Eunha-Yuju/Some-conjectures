import DengCotangentTensor

/-! # Transposition of a multilinear differential tensor

For a finite locally free M, the inverse of contraction is regular even
when the coefficient sheaf K is not locally free. We use dual frames only
on a neighbourhood of each point; the transposed tensor is intrinsic.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {M K : ModSh.{0,0,0} X.𝒪} {d : ℕ} {H : X.Line}

/-- Reconstruction from any basis; neither the tensor nor the first
factor is assumed decomposable or locally free. -/
theorem contractRight_reconstruct (hM : M.VB) (x : X) {ι : Type} [Fintype ι]
    (b : Basis ι (X.𝒪 x) (M x)) (t : (K.tensor M) x) :
    (∑ j, contractRight K hM x t (b.coord j) ⊗ₜ[X.𝒪 x] b j) = t := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      Finset.sum_add_distrib, ht, hu]
  | tmul u v =>
    calc
      _ = ∑ j, u ⊗ₜ[X.𝒪 x] (b.repr v j • b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [contractRight_tmul hM x u v (b.coord j), Basis.coord_apply,
            TensorProduct.smul_tmul]
      _ = _ := by rw [← TensorProduct.tmul_sum, b.sum_repr]

/-- Contraction is an equivalence on every stalk. -/
def contractRightEquiv (K : ModSh.{0,0,0} X.𝒪) (hM : M.VB) (x : X) :
    (K.tensor M) x ≃ₗ[X.𝒪 x] (cotDual hM x →ₗ[X.𝒪 x] K x) := by
  classical
  let := (hM x).free
  let := (hM x).finite
  let b := Module.Free.chooseBasis (X.𝒪 x) (M x)
  refine LinearEquiv.ofBijective (contractRight K hM x) ⟨?_,?_⟩
  · intro t u he
    rw [← contractRight_reconstruct hM x b t, he, contractRight_reconstruct]
  · intro f
    refine ⟨∑ i, f (b.coord i) ⊗ₜ[X.𝒪 x] b i, ?_⟩
    apply b.dualBasis.ext
    intro j
    rw [map_sum, LinearMap.sum_apply, Basis.coe_dualBasis]
    rw [Finset.sum_eq_single j]
    · rw [contractRight_tmul hM x _ _ (b.coord j)]
      simp [Basis.coord_apply]
    · intro i _ hij
      rw [contractRight_tmul hM x _ _ (b.coord j)]
      simp [Basis.coord_apply, Ne.symm hij]
    · simp

/-- The inverse is the same finite expansion in every local frame. -/
theorem contractRightEquiv_symm (hM : M.VB) (x : X) {ι : Type} [Fintype ι]
    (b : Basis ι (X.𝒪 x) (M x)) (f : cotDual hM x →ₗ[X.𝒪 x] K x) :
    (contractRightEquiv K hM x).symm f = ∑ j, f (b.coord j) ⊗ₜ[X.𝒪 x] b j := by
  have hf : contractRight K hM x ((contractRightEquiv K hM x).symm f) = f :=
    (contractRightEquiv K hM x).apply_symm_apply f
  exact (contractRight_reconstruct hM x b _).symm.trans (by rw [hf])

/-- Extend a dual basis at a point and verify the duality equations
on a common neighbourhood. -/
theorem dualFrame_near (hM : M.VB) (x : X) {ι : Type} [Fintype ι]
    {U : Set X} (hu : U ∈ 𝓝 x) (s : ι → M.Raw) (hs : ∀ i, M.RegOn U (s i))
    (hb : ∀ y ∈ U, ∃ b : Basis ι (X.𝒪 y) (M y), ∀ i, b i = s i y) :
    ∃ e : ι → (cotDual hM).Raw, (∀ i, (cotDual hM).RegAt x (e i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : Basis ι (X.𝒪 y) (M y),
        (∀ i, b i = s i y) ∧ ∀ i, b.coord i = e i y := by
  classical
  have hx := mem_of_mem_nhds hu
  obtain ⟨b,hb'⟩ := hb x hx
  choose e he he' using fun i => (cotDual hM).exists_regAt (x := x) (b.coord i)
  refine ⟨e,he,?_⟩
  have hδ : ∀ᶠ y in 𝓝 x, ∀ i j, e i y (s j y) = (if j = i then 1 else 0) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ha := hM.fp.regAt_ihom_iff.mp (he i) _ (hs j hx)
    by_cases hij : j = i
    · subst j
      simp only [↓reduceIte]
      exact ha.eventuallyEq (X.𝒪.regAt_one x) (by rw [he', ← hb']; simp [Basis.coord_apply])
    · simp only [hij, ↓reduceIte]
      exact ha.eventuallyEq (X.𝒪.regAt_zero x) (by rw [he', ← hb']; simp [Basis.coord_apply, hij])
  filter_upwards [hu,hδ] with y hy hy'
  obtain ⟨c,hc⟩ := hb y hy
  refine ⟨c,hc,fun i => c.ext fun j => ?_⟩
  rw [Basis.coord_apply, Basis.repr_self, hc, hy', Finsupp.single_apply]

/-- Regularity follows from evaluation on regular dual sections. In
particular we never have to extend a generic dual vector globally. -/
theorem transpose_regAt (hM : M.VB) (x : X)
    (u : ∀ y, cotDual hM y →ₗ[X.𝒪 y] K y)
    (hu : ∀ e : (cotDual hM).Raw, (cotDual hM).RegAt x e → K.RegAt x (fun y => u y (e y))) :
    (K.tensor M).RegAt x (fun y => (contractRightEquiv K hM y).symm (u y)) := by
  classical
  obtain ⟨ι,hι,U,hU,hf⟩ := hM x
  let := Fintype.ofFinite ι
  obtain ⟨s,hs,hb⟩ := ModSh.freeOn_iff_basis.mp hf
  obtain ⟨e,he,hnear⟩ := dualFrame_near hM x hU s hs hb
  have hr := (K.tensor M).regAt_sum (I := Finset.univ) fun i _ =>
    ModSh.regAt_tmul (hu (e i) (he i)) (hs i (mem_of_mem_nhds hU))
  apply hr.congr
  filter_upwards [hnear] with y hy
  obtain ⟨b,hb',he'⟩ := hy
  rw [Finset.sum_apply, contractRightEquiv_symm hM y b]
  exact Finset.sum_congr rfl fun j _ => by rw [he',hb']

/-- Move the last covector input to an ordinary tensor factor. -/
def tensorizeLast (hM : M.VB)
    (φ : ModSh.Multi (fun _ : Fin (d+1) => cotDual hM) K) :
    ModSh.Multi (fun _ : Fin d => cotDual hM) (K.tensor M) where
  stalk x := (contractRightEquiv K hM x).symm.toLinearMap.compMultilinearMap (φ x).curryRight
  good := by
    refine Sheets.map_of_regAt fun x v hv => transpose_regAt hM x
      (fun y => (φ y).curryRight (v y)) ?_
    intro e he
    apply φ.regAt (v := fun i y => Fin.snoc (α := fun _ : Fin (d+1) => cotDual hM y) (v y) (e y) i)
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using he
    | cast i => simpa only [Fin.snoc_castSucc] using ModSh.regAt_pi_iff.mp hv i

/-- Evaluation at the original tuple recovers the original value. -/
theorem tensorizeLast_apply (hM : M.VB)
    (φ : ModSh.Multi (fun _ : Fin (d+1) => cotDual hM) K) (x : X)
    (v : Fin (d+1) → cotDual hM x) :
    contractRight K hM x (tensorizeLast hM φ x (Fin.init v)) (v (Fin.last d)) = φ x v := by
  change (contractRightEquiv K hM x) ((contractRightEquiv K hM x).symm
    ((φ x).curryRight (Fin.init v))) (v (Fin.last d)) = _
  rw [LinearEquiv.apply_symm_apply, MultilinearMap.curryRight_apply, Fin.snoc_init_self]

#print axioms tensorizeLast_apply
end Positive.Active.Deng
end

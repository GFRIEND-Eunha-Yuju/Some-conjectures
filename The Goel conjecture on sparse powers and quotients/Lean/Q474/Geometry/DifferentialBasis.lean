import Q474.Geometry.Plucker
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Kaehler.Basic

/-! Dualizing a basis of differentials gives a basis of derivations. -/

namespace Q474.Geometry

variable {K F κ ι : Type*} [Field K] [Field F] [Algebra K F]

/-- Logarithmic differentials of a system of nonzero field generators span
the module of differentials. -/
theorem span_dlog (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Submodule.span F (Set.range fun i => (x i)⁻¹ • KaehlerDifferential.D K F (x i)) = ⊤ := by
  let d := KaehlerDifferential.D K F
  let V := Submodule.span F (Set.range fun i => (x i)⁻¹ • d (x i))
  change V = ⊤
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation K F]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin K (Set.range x) := by rw [hgen]; trivial
  refine IntermediateField.adjoin_induction K (p := fun y _ => d y ∈ V) ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    have h : (x i)⁻¹ • d (x i) ∈ V := Submodule.subset_span ⟨i, rfl⟩
    simpa only [smul_smul, mul_inv_cancel₀ (hx i), one_smul] using V.smul_mem (x i) h
  · intro c
    rw [d.map_algebraMap]
    exact V.zero_mem
  · intro y z _ _ hy hz
    rw [map_add]
    exact V.add_mem hy hz
  · intro y _ hy
    by_cases h : y = 0
    · rw [h, inv_zero, map_zero]
      exact V.zero_mem
    have hprod := d.leibniz y y⁻¹
    rw [mul_inv_cancel₀ h, d.map_one_eq_zero] at hprod
    have hm : y • d y⁻¹ ∈ V := by
      rw [eq_neg_of_add_eq_zero_left hprod.symm]
      exact V.neg_mem (V.smul_mem _ hy)
    simpa only [smul_smul, inv_mul_cancel₀ h, one_smul] using V.smul_mem y⁻¹ hm
  · intro y z _ _ hy hz
    rw [d.leibniz]
    exact V.add_mem (V.smul_mem y hz) (V.smul_mem z hy)

variable [Fintype ι] [DecidableEq ι]

/-- Replace one basis vector at a time by a member of the spanning family,
retaining a nonzero determinant at each step. -/
theorem exists_det_ne_zero_of_span {V : Type*} [AddCommGroup V] [Module F V]
    (b : Module.Basis ι F V) (v : κ → V) (hv : Submodule.span F (Set.range v) = ⊤) :
    ∃ j : ι → κ, b.det (fun i => v (j i)) ≠ 0 := by
  classical
  have step (s : Finset ι) :
      ∃ w : ι → V, b.det w ≠ 0 ∧ ∀ i ∈ s, w i ∈ Set.range v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b, by rw [b.det_self]; exact one_ne_zero, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w, hw, hmem⟩ := ih
      let L : V →ₗ[F] F := b.det.toMultilinearMap.toLinearMap w i
      have hex : ∃ k, L (v k) ≠ 0 := by
        by_contra hn
        have hker : Submodule.span F (Set.range v) ≤ LinearMap.ker L := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          apply LinearMap.mem_ker.mpr
          by_contra h
          exact hn ⟨k, h⟩
        rw [hv] at hker
        have hz : L (w i) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
        change b.det (Function.update w i (w i)) = 0 at hz
        exact hw (by simpa using hz)
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update w i (v k), hk, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [Function.update_self]
        exact ⟨k, rfl⟩
      · rw [Function.update_of_ne (show l ≠ i from fun h => hi (h ▸ hl))]
        exact hmem l hl
  obtain ⟨w, hw, hmem⟩ := step Finset.univ
  choose j hj using fun i => hmem i (Finset.mem_univ i)
  refine ⟨j, ?_⟩
  rw [show (fun i => v (j i)) = w from funext hj]
  exact hw

theorem exists_dlog_det (b : Module.Basis ι F Ω[F⁄K]) (x : κ → F)
    (hx : ∀ i, x i ≠ 0) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    ∃ j : ι → κ, b.det (fun i => (x (j i))⁻¹ • KaehlerDifferential.D K F (x (j i))) ≠ 0 :=
  exists_det_ne_zero_of_span b _ (span_dlog x hx hgen)

noncomputable def differentialBasis (b : Module.Basis ι F Ω[F⁄K]) :
    Module.Basis ι F (Derivation K F F) :=
  b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation K F)

theorem differentialBasis_apply (b : Module.Basis ι F Ω[F⁄K]) (l : ι) (z : F) :
    differentialBasis b l z = b.repr (KaehlerDifferential.D K F z) l := by
  rw [differentialBasis, Module.Basis.map_apply]
  exact b.dualBasis_apply l (KaehlerDifferential.D K F z)

theorem differentialBasis_log (b : Module.Basis ι F Ω[F⁄K]) (l : ι) (z : F) :
    differentialBasis b l z / z =
      b.repr (z⁻¹ • KaehlerDifferential.D K F z) l := by
  rw [differentialBasis_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

theorem logPivot_det (b : Module.Basis ι F Ω[F⁄K]) (x : κ → F) (j : ι → κ) :
    (logPivot x (differentialBasis b) j).det =
      b.det (fun i => (x (j i))⁻¹ • KaehlerDifferential.D K F (x (j i))) := by
  rw [b.det_apply]
  apply congrArg Matrix.det
  ext l i
  exact differentialBasis_log b l (x (j i))

omit [Fintype ι] in
theorem logPivot_updateCol (x : κ → F) (D : ι → Derivation K F F)
    (j : ι → κ) (m : ι) (i : κ) :
    (logPivot x D j).updateCol m (fun l => D l (x i) / x i) =
      logPivot x D (Function.update j m i) := by
  ext l k
  by_cases h : k = m
  · subst k
    rw [Matrix.updateCol_self]
    simp [logPivot]
  · rw [Matrix.updateCol_ne h]
    simp [logPivot, Function.update_of_ne h]

theorem pluckerRatio_eq_det_div (b : Module.Basis ι F Ω[F⁄K]) (x : κ → F) (j : ι → κ)
    (m : ι) (i : κ) :
    pluckerRatio x (differentialBasis b) j m i =
      b.det (fun l => (x (Function.update j m i l))⁻¹ •
        KaehlerDifferential.D K F (x (Function.update j m i l))) /
      b.det (fun l => (x (j l))⁻¹ • KaehlerDifferential.D K F (x (j l))) := by
  rw [pluckerRatio, logPivot_updateCol, logPivot_det, logPivot_det]

theorem differentialBasis_expand (b : Module.Basis ι F Ω[F⁄K]) (x : κ → F) (j : ι → κ)
    (hdet : b.det (fun i => (x (j i))⁻¹ • KaehlerDifferential.D K F (x (j i))) ≠ 0)
    (T : Derivation K F F) (i : κ) :
    T (x i) / x i =
      ∑ m, pluckerRatio x (differentialBasis b) j m i * (T (x (j m)) / x (j m)) :=
  pluckerRatio_expand x (differentialBasis b) j (by rwa [logPivot_det])
    (differentialBasis b).span_eq T i

end Q474.Geometry

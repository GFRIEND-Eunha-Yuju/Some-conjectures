import Q476.GeomGenericSource
import Q476.GeomGenericIterate

/-! Local representatives and the pullback at the generic point.

The polynomial representatives used for iteration may vanish together
at some points. Their minors with any tuple representing the same map
vanish on the tuple's open chart and hence at the generic point. -/

namespace Q476.GeomLocalGeneric

open Algo GeomLegalChart MvPolynomial
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem homo_iff (g : ProjectiveLoci charts components) (hirr : IsIrreducible g.surface)
    (j₀ : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j₀ f)
    (p : MvPolynomial (Fin d) L) {m : ℕ} (hp : p.IsHomogeneous m) :
    aeval f p = 0 ↔ ∀ z ∈ g.surface, eval z.val p = 0 := by
  rw [source p]
  constructor
  · intro h
    let V := {z : NormalPoint L d | z.val j₀ ≠ 0}
    have ho : IsOpen V := by
      simpa only [V, eval_X] using isOpen_homogeneous_ne (isHomogeneous_X L j₀)
    have hn : (g.surface ∩ V).Nonempty := least.1
    have sub : g.surface ∩ V ⊆ {z : NormalPoint L d | eval z.val p = 0} :=
      fun z hz => h z hz.1 ((one_iff_ne_zero least z hz.1).mpr hz.2)
    have hs := (subset_closure_inter_of_isPreirreducible_of_isOpen hirr.2 ho hn).trans
      (closure_minimal sub (isClosed_homogeneous_zero hp))
    exact fun _ hz => hs hz
  · exact fun h z hz _ => h z hz

/-- A polynomial identity on a nonempty open trace holds at the generic
point. Padding is needed because the identity need not be homogeneous. -/
theorem zero_of_open (g : ProjectiveLoci charts components) (hirr : IsIrreducible g.surface)
    (j₀ : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j₀ f)
    (U : Set (NormalPoint L d)) (ho : IsOpen U) (hn : (U ∩ g.surface).Nonempty)
    (p : MvPolynomial (Fin d) L) (h : ∀ z ∈ U ∩ g.surface, eval z.val p = 0) :
    aeval f p = 0 := by
  obtain ⟨m,q,hq,eq⟩ := GeomGenericSource.unit_form j₀ p
  have sub : g.surface ∩ U ⊆ {z : NormalPoint L d | eval z.val (X j₀ * q) = 0} := by
    intro z hz
    change eval z.val (X j₀ * q) = 0
    rw [map_mul, eval_X]
    by_cases hzero : z.val j₀ = 0
    · rw [hzero, zero_mul]
    · rw [eq _ ((one_iff_ne_zero least z hz.1).mpr hzero), h z ⟨hz.2,hz.1⟩, mul_zero]
  have hne : (g.surface ∩ U).Nonempty := by rw [Set.inter_comm]; exact hn
  have hs := (subset_closure_inter_of_isPreirreducible_of_isOpen hirr.2 ho hne).trans
    (closure_minimal sub (isClosed_homogeneous_zero ((isHomogeneous_X L j₀).mul hq)))
  apply (source p).mpr
  intro z hz hj
  have hv : eval z.val (X j₀ * q) = 0 := hs hz
  rwa [map_mul, eval_X, hj, one_mul, eq _ hj] at hv

theorem generic (g : ProjectiveLoci charts components) (hirr : IsIrreducible g.surface)
    (j₀ : Fin d) (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀)
    (f : Fin d → E) (source : GeomGenericSource.Generic g j₀ f) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (a : E) (ha : a ≠ 0) (pull : ∀ j, aeval f (c j).toMv = a * φ (f j))
    (N : ℕ) (U : Set (NormalPoint L d)) (ho : IsOpen U) (hn : (U ∩ g.surface).Nonempty)
    (dom : U ∩ g.surface ⊆ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) N)
    {m : ℕ} (P : Fin d → MvPolynomial (Fin d) L) (hp : ∀ i, (P i).IsHomogeneous m)
    (rep : ∀ z ∈ U ∩ g.surface, ∃ t : L, t ≠ 0 ∧
      ((definedValue charts)^[N] z).val = t • (fun i => eval z.val (P i))) :
    ∃ w : E, w ≠ 0 ∧ ∀ i, aeval f (P i) = w * (φ ^ N) (f i) := by
  have hf : f j₀ = 1 := by
    have e := (source (X j₀ - 1)).mpr (fun z _ hz => by simp [hz])
    simpa only [map_sub, aeval_X, map_one, sub_eq_zero] using e
  obtain ⟨H, ⟨b,hb,hH⟩, hval⟩ :=
    GeomGenericIterate.representatives g f φ c hc a ha pull N
  have cross (i : Fin d) : aeval f (P i) = aeval f (P j₀) * (φ ^ N) (f i) := by
    have h : aeval f (P i * H j₀ - P j₀ * H i) = 0 := by
      apply zero_of_open g hirr j₀ least f source U ho hn
      intro z hz
      obtain ⟨r, hr⟩ := hval z (dom hz)
      obtain ⟨t, _, ht⟩ := rep z hz
      rw [map_sub, map_mul, map_mul, hr j₀, hr i, ht, Pi.smul_apply, Pi.smul_apply]
      simp only [smul_eq_mul]
      ring
    rw [map_sub, sub_eq_zero, map_mul, map_mul, hH j₀, hH i, hf, map_one, mul_one] at h
    exact mul_right_cancel₀ hb (h.trans (by ring))
  refine ⟨aeval f (P j₀), ?_, cross⟩
  intro hzero
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r, _, hr⟩ := rep z hz
  apply normalPoint_ne_zero ((definedValue charts)^[N] z)
  funext i
  have h : aeval f (P i) = 0 := by rw [cross i, hzero, zero_mul]
  have hv := (homo_iff g hirr j₀ least f source (P i) (hp i)).mp h z hz.2
  rw [hr, Pi.smul_apply, smul_eq_mul, hv, mul_zero, Pi.zero_apply]

end Q476.GeomLocalGeneric

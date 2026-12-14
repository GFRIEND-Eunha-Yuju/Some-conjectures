import Q476.GeomIteratedAtlas

/-! A single polynomial tuple represents every iterate on its legal locus
up to a factor that may vanish at individual points. Its value at the
generic point is a nonzero multiple of the pullback tuple. -/

namespace Q476.GeomGenericIterate

open Algo MvPolynomial

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {d t : ℕ}

theorem aeval_smul {p : MvPolynomial (Fin d) L} {m : ℕ} (hp : p.IsHomogeneous m)
    (x : Fin d → E) (a : E) :
    aeval (a • x) p = a ^ m * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map,
    (hp.map (algebraMap L E)).eval_smul]

theorem domain_last {Y : Type*} {S D : Set Y} {u : Y → Y}
    (n : ℕ) {z : Y} (hz : z ∈ iteratedDomain S D u (n+1)) :
    z ∈ iteratedDomain S D u n ∧ u^[n] z ∈ S := by
  induction n generalizing z with
  | zero =>
    rw [iteratedDomain] at hz
    exact ⟨hz.1.1, hz.1.1⟩
  | succ n ih =>
    rw [iteratedDomain] at hz
    obtain ⟨hd, hs⟩ := ih (z := u z) hz.2
    rw [iteratedDomain, Function.iterate_succ_apply]
    exact ⟨⟨hz.1, hd⟩, hs⟩

variable [DecidableEq L] {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem scale (g : ProjectiveLoci charts components)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (z : NormalPoint L d) (hz : z ∈ g.surface) :
    ∃ a : L, ∀ j, eval z.val (c j).toMv = a * (definedValue charts z).val j := by
  by_cases hn : chartValue c z.val = 0
  · refine ⟨0, fun j => ?_⟩
    rw [zero_mul, ← PolyExpr.value_eq_eval]
    exact congrFun hn j
  obtain ⟨u, hu, he⟩ := GeomIteratedAtlas.chart_scale g c hc z hz hn
  refine ⟨u⁻¹, fun j => ?_⟩
  rw [← PolyExpr.value_eq_eval, he, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hu] <;> rfl

theorem representatives (g : ProjectiveLoci charts components)
    (f : Fin d → E) (φ : E →ₐ[L] E)
    (c : Fin d → PolyExpr (Fin d) L) (hc : c ∈ charts)
    (a : E) (ha : a ≠ 0) (pull : ∀ j, aeval f (c j).toMv = a * φ (f j))
    (n : ℕ) :
    ∃ P : Fin d → MvPolynomial (Fin d) L,
      (∃ b : E, b ≠ 0 ∧ ∀ j, aeval f (P j) = b * (φ ^ n) (f j)) ∧
      ∀ z ∈ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) n,
        ∃ r : L, ∀ j, eval z.val (P j) = r * ((definedValue charts)^[n] z).val j := by
  induction n with
  | zero =>
    refine ⟨X, ⟨1, one_ne_zero, fun j => ?_⟩, fun z _ => ⟨1, fun j => ?_⟩⟩
    · rw [aeval_X, pow_zero, one_mul] <;> rfl
    · simp
  | succ n ih =>
    obtain ⟨P, ⟨b, hb, hP⟩, hp⟩ := ih
    obtain ⟨m, hm⟩ := g.homogeneous c hc
    refine ⟨fun j => aeval P (c j).toMv, ⟨b ^ m * (φ ^ n) a,
      mul_ne_zero (pow_ne_zero _ hb) ((map_ne_zero_iff _ (φ ^ n).injective).mpr ha),
      fun j => ?_⟩, ?_⟩
    · have hv : (fun i => aeval f (P i)) = b • (fun i => (φ ^ n) (f i)) := funext hP
      rw [comp_aeval_apply, hv, aeval_smul (hm j), ← comp_aeval_apply f (φ ^ n),
        pull j, map_mul, pow_succ, mul_assoc] <;> rfl
    · intro z hz
      obtain ⟨hz', hlast⟩ := domain_last n hz
      obtain ⟨r, hr⟩ := hp z hz'
      obtain ⟨u, hu⟩ := scale g c hc _ hlast
      have hv : (fun i => eval z.val (P i)) = r • ((definedValue charts)^[n] z).val :=
        funext hr
      refine ⟨r ^ m * u, fun j => ?_⟩
      change aeval z.val (aeval P (c j).toMv) = _
      rw [comp_aeval_apply]
      change eval (fun i => eval z.val (P i)) (c j).toMv = _
      rw [hv, (hm j).eval_smul, hu j, Function.iterate_succ_apply', mul_assoc]

end Q476.GeomGenericIterate

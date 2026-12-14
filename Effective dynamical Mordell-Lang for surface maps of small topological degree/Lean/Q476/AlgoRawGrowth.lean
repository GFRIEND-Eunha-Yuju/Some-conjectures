import Q476.AlgoAction

/-! The degree condition is stated on the original tuple. Its definition
does not refer to a computed atlas. -/
namespace Q476.Algo.LocalCharts

open MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  [prime : (geometricIdeal E).IsPrime]

def SmallTopologicalDegree : Prop :=
  ∀ j : Fin d, IsLeast {i : Fin d | ∃ z : NormalPoint (Closure.F K) d,
      z.val ∈ zeroLocus (Closure.F K) (geometricIdeal E) ∧ z.val i ≠ 0} j →
    ∀ φ : GeomGenericCone.E (geometricIdeal E) j →ₐ[Closure.F K]
        GeomGenericCone.E (geometricIdeal E) j,
      ActsOnChart (geometricIdeal E) j φ (mapChart (algebraMap K (Closure.F K)) F) →
        MixedGrowth (Submodule.span (Closure.F K)
          (Set.range (GeomGenericCone.f (geometricIdeal E) j))) φ

theorem original_action (h : InputValid E F) (j : Fin d)
    (nonzero : GeomGenericCone.x (geometricIdeal E) j ≠ 0)
    (φ : GeomGenericCone.E (geometricIdeal E) j →ₐ[Closure.F K]
      GeomGenericCone.E (geometricIdeal E) j)
    (G : Fin d → PolyExpr (Fin d) K) (member : G ∈ atlas E F h)
    (action : ActsOnChart (geometricIdeal E) j φ (mapChart (algebraMap K (Closure.F K)) G)) :
    ActsOnChart (geometricIdeal E) j φ (mapChart (algebraMap K (Closure.F K)) F) := by
  let f := GeomGenericCone.f (geometricIdeal E) j
  let value := (aeval f : MvPolynomial (Fin d) (Closure.F K) →ₐ[Closure.F K]
    GeomGenericCone.E (geometricIdeal E) j).toRingHom.comp
      (MvPolynomial.map (algebraMap K (Closure.F K)))
  have same (q : PolyExpr (Fin d) K) :
      aeval f (q.mapCoeffs (algebraMap K (Closure.F K))).toMv = value q.toMv := by
    rw [PolyExpr.toMv_mapCoeffs]
    rfl
  obtain ⟨m, degree⟩ := h.degree
  have good : classes value F ≠ 0 := by
    intro zero
    apply h.generic
    funext i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply restrict_geometricIdeal E h.prime
    apply (GeomGenericCone.homogeneous_test (geometricIdeal E) j nonzero
      ((degree i).map (algebraMap K (Closure.F K)))).mp
    exact congrFun zero i
  have cross : Cross (classes value F) (classes value G) := by
    obtain ⟨l, ldeg⟩ := atlas_homogeneous E F h G member
    intro i t
    let q := (G i).toMv * (F t).toMv - (G t).toMv * (F i).toMv
    have z : q ∈ equationIdeal E := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      unfold q
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact atlas_valid E F h G member i t
    have mem : MvPolynomial.map (algebraMap K (Closure.F K)) q ∈ geometricIdeal E := by
      rw [geometricIdeal_eq]
      exact Ideal.mem_map_of_mem _ z
    have hom := ((ldeg i).mul (degree t)).sub ((ldeg t).mul (degree i))
    have van : value q = 0 :=
      (GeomGenericCone.homogeneous_test (geometricIdeal E) j nonzero
        (hom.map (algebraMap K (Closure.F K)))).mpr mem
    unfold q at van
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at van
    exact van
  obtain ⟨s, hs, act⟩ := action
  have scale (i : Fin d) : classes value G i = s * φ (f i) :=
    (same (G i)).symm.trans (act i)
  have unit : φ (f j) = 1 := by
    rw [show f j = 1 from GeomGenericCone.unit _ j nonzero, map_one]
  obtain ⟨r, hr, eq⟩ := scale_of_cross (w := fun i => φ (f i)) good cross hs scale j unit
  exact ⟨r, hr, fun i => (same (F i)).trans (eq i)⟩

theorem growth_on_atlas (h : InputValid E F) (table : Growth.RationalTable K)
    (P : NormalPoint K d) (target : List (PolyExpr (Fin d) K))
    (small : SmallTopologicalDegree E F) :
    (rationalInstance E F h table P target).SmallTopologicalDegree (geometricIdeal E) := by
  intro j least φ act
  have locus := rationalInstance_locus E F h table P target
  have expected : IsLeast {i : Fin d | ∃ z : NormalPoint (Closure.F K) d,
      z.val ∈ zeroLocus (Closure.F K) (geometricIdeal E) ∧ z.val i ≠ 0} j := by
    simpa only [locus] using least
  obtain ⟨G, member, action⟩ := act
  change G ∈ (atlas E F h).map (mapChart (algebraMap K (Closure.F K))) at member
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
  have nonzero : GeomGenericCone.x (geometricIdeal E) j ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := expected.1
    intro zero
    have mem := (GeomGenericCone.aeval_x_zero (geometricIdeal E) (X j)).mp
      (by rw [aeval_X, zero])
    have van : eval z.val (X j : MvPolynomial (Fin d) (Closure.F K)) = 0 := hz _ mem
    rw [eval_X] at van
    exact hn van
  exact small j expected φ (original_action E F h j nonzero φ c hc action)

end Q476.Algo.LocalCharts

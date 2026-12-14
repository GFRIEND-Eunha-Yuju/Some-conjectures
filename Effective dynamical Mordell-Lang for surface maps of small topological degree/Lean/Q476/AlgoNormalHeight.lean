import Q476.AlgoNormalize
import Q476.GrowthAbsolute
import Q476.GeomPlaces

/-! The height used in the local estimates and the Northcott input for normalized points. -/

namespace Q476.Algo

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

noncomputable def normalHeight (p : NormalPoint K d) : ℝ :=
  GeomPlaces.normalizedHeight p.val

theorem normalHeight_eq (p : NormalPoint K d) :
    normalHeight p = GeomPlaces.normalizedHeight p.val := rfl

theorem normalHeight_eq_absolute (p : NormalPoint K d) :
    normalHeight p = Growth.absoluteHeight (asProjective p) :=
  (Growth.absoluteHeight_mk (normalPoint_ne_zero p)).symm

theorem normalHeight_nonneg (p : NormalPoint K d) : 0 ≤ normalHeight p := by
  rw [normalHeight_eq_absolute]
  exact Growth.absoluteHeight_nonneg _

theorem normalHeight_northcott (t : ℝ) :
    {p : NormalPoint K d | normalHeight p ≤ t}.Finite := by
  classical
  simp_rw [normalHeight_eq_absolute]
  exact Growth.embedded_northcott (embed := asProjective)
    (asProjective_bijective (K := K) (d := d)).injective t

theorem normalHeight_decode [DecidableEq K] (v : {v : Fin d → K // v ≠ 0}) :
    normalHeight (decode v) = GeomPlaces.normalizedHeight v.val := by
  rw [normalHeight_eq_absolute, asProjective_decode]
  exact Growth.absoluteHeight_mk v.property

theorem normalHeight_embedded_northcott {X : Type*} {embed : X → NormalPoint K d}
    (hinj : Function.Injective embed) (t : ℝ) :
    {x : X | normalHeight (embed x) ≤ t}.Finite :=
  (normalHeight_northcott (K := K) (d := d) t).preimage hinj.injOn

end Q476.Algo

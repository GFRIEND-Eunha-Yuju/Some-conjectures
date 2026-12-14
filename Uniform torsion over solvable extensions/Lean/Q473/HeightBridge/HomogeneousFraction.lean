import Q473.HeightBridge.Homogenize
import Q473.HeightBridge.Presentation

namespace Q473.Height

variable {P D k : Type*} [Field k] {x : P → D → k} {i0 : D}
  {good : P → Prop} {u v w : P → k}

/-- A quotient of two affine chart expressions is given by two homogeneous
forms of degree equal to the sum of the original degrees. Padding the first
on the right and the second on the left gives the same index type. -/
theorem HasChartPresentation.fraction
    (hu : HasChartPresentation x i0 good u) (hv : HasChartPresentation x i0 good v)
    (hx : ∀ p, good p → x p i0 ≠ 0) (hne : ∀ p, good p → v p ≠ 0)
    (hw : ∀ p, good p → w p = u p / v p) :
    HasHomogeneousPresentation x w good := by
  obtain ⟨d, n, c, a, hnum⟩ := hu
  obtain ⟨e, m, b, r, hden⟩ := hv
  refine ⟨d + e, n, m, c, (fun i => Fin.append (a i) (fun _ : Fin e => i0)),
    b, (fun i => Fin.append (fun _ : Fin d => i0) (r i)), ?_⟩
  intro p hp
  have hnonzero : FormValue (x p) b r ≠ 0 := by
    intro hz
    apply hne p hp
    rw [hden p hp, hz, zero_div]
  change FormValue (x p) b (fun i => Fin.append (fun _ : Fin d => i0) (r i)) ≠ 0 ∧
    w p = FormValue (x p) c (fun i => Fin.append (a i) (fun _ : Fin e => i0)) /
      FormValue (x p) b (fun i => Fin.append (fun _ : Fin d => i0) (r i))
  rw [FormValue_pad_left (x p) b r i0 d, FormValue_pad_right (x p) c a i0 e]
  refine ⟨mul_ne_zero hnonzero (pow_ne_zero d (hx p hp)), ?_⟩
  rw [hw p hp, hnum p hp, hden p hp]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Q473.Height

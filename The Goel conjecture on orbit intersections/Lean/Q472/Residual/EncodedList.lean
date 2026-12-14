import Q472.FieldModel.PolyCode
import Q472.Encoding.Family

/-!
Coefficient lists for the signed polynomial family used in the height bound.
The weights act on coordinates before the sign of each orbit is applied.
-/

namespace Q472.Residual.EncodedList

variable {K I J : Type*} [Field K] {d : ℕ}

def code (P : I → Fin d → List K) (Q : J → Fin d → List K) (w : Fin d → ℕ) :
    I ⊕ J → List K :=
  Sum.elim (fun i => FieldModel.PolyCode.combine (fun l => (w l : K)) (P i))
    (fun j => FieldModel.Lists.scale (-1)
      (FieldModel.PolyCode.combine (fun l => (w l : K)) (Q j)))

theorem combine_spec (p : Fin d → List K) (w : Fin d → ℕ) :
    FieldModel.Lists.poly (FieldModel.PolyCode.combine (fun l => (w l : K)) p) =
      Encoding.Weighted.poly (fun l => (w l : K)) (fun l => FieldModel.Lists.poly (p l)) := by
  rw [FieldModel.PolyCode.combine_spec, Encoding.Weighted.poly]
  refine Finset.sum_congr rfl ?_
  intro l _
  exact mul_comm _ _

theorem code_spec (P : I → Fin d → List K) (Q : J → Fin d → List K)
    (w : Fin d → ℕ) (z : I ⊕ J) :
    FieldModel.Lists.poly (code P Q w z) =
      Encoding.Family.polynomials (fun i l => FieldModel.Lists.poly (P i l))
        (fun j l => FieldModel.Lists.poly (Q j l)) w z := by
  cases z with
  | inl i => exact combine_spec (P i) w
  | inr j =>
    change FieldModel.Lists.poly (FieldModel.Lists.scale (-1)
      (FieldModel.PolyCode.combine (fun l => (w l : K)) (Q j))) =
        -Encoding.Weighted.poly (fun l => (w l : K)) (fun l => FieldModel.Lists.poly (Q j l))
    rw [FieldModel.Lists.poly_scale, combine_spec (Q j) w, map_neg, map_one, neg_one_mul]

end Q472.Residual.EncodedList

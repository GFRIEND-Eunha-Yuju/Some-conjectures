import Mathlib

/-!
For Q472, splitting in a proposed simple extension can be certified by
one equality of bivariate rational polynomials.  Repeated roots are retained.
The input polynomial defining the extension is supplied separately.
-/

namespace Q472.FieldModel.Lift

open Polynomial

private theorem map_eq_iff_lift (P : Polynomial ℚ)
    (U V : Polynomial (Polynomial ℚ)) :
    U.map (AdjoinRoot.mk P) = V.map (AdjoinRoot.mk P) ↔
      ∃ q, U = V + C P * q := by
  have h : U.map (AdjoinRoot.mk P) = V.map (AdjoinRoot.mk P) ↔
      C P ∣ U - V := by
    rw [C_dvd_iff_dvd_coeff]
    constructor
    · intro he i
      rw [coeff_sub, ← AdjoinRoot.mk_eq_mk, ← coeff_map, ← coeff_map, he]
    · intro hd
      apply Polynomial.ext
      intro i
      rw [coeff_map, coeff_map, AdjoinRoot.mk_eq_mk, ← coeff_sub]
      exact hd i
  rw [h]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [← hq, add_comm V, sub_add_cancel]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, add_sub_cancel_left]⟩

private theorem lift_roots (P : Polynomial ℚ) (m : Multiset (AdjoinRoot P)) :
    ∃ r : List (Polynomial ℚ), (m.map (fun a => X - C a)).prod =
      ((r.map (fun a => X - C a)).prod).map (AdjoinRoot.mk P) := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | cons a m ih =>
    obtain ⟨r, hr⟩ := ih
    have hs : Function.Surjective (AdjoinRoot.mk P) := by
      apply AdjoinRoot.mk_surjective
    obtain ⟨b, rfl⟩ := hs a
    refine ⟨b :: r, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, List.map_cons, List.prod_cons,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hr]

theorem lift_iff (P F : Polynomial ℚ) [Fact (Irreducible P)] (hF : F.Monic) :
    (F.map (algebraMap ℚ (AdjoinRoot P))).Splits ↔
      ∃ (r : List (Polynomial ℚ)) (q : Polynomial (Polynomial ℚ)),
        F.map (C : ℚ →+* Polynomial ℚ) =
          (r.map (fun a => X - C a)).prod + C P * q := by
  have hmap : (F.map (C : ℚ →+* Polynomial ℚ)).map (AdjoinRoot.mk P) =
      F.map (algebraMap ℚ (AdjoinRoot P)) := by
    rw [Polynomial.map_map]
    rfl
  constructor
  · intro h
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp h
    rw [(hF.map (algebraMap ℚ (AdjoinRoot P))).leadingCoeff, C_1, one_mul] at hm
    obtain ⟨r, hr⟩ := lift_roots P m
    refine ⟨r, (map_eq_iff_lift P _ _).mp ?_⟩
    exact hmap.trans (hm.trans hr)
  · rintro ⟨r, q, hq⟩
    have he := (map_eq_iff_lift P (F.map C)
      (r.map (fun a => X - C a)).prod).mpr ⟨q, hq⟩
    rw [← hmap, he]
    apply Splits.map
    apply Splits.listProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact Splits.X_sub_C a

end Q472.FieldModel.Lift

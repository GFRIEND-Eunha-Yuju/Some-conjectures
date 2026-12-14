import Q476.GeomGenericCone
import Q476.GeomPointedRelations
import Q476.GeomAffineRatios

/-! Moving generic points between two independent affine charts. -/

namespace Q476.GeomUnitGeneric

open Algo MvPolynomial
open scoped Q476.Algo.Zariski

variable {L E M : Type*} [Field L] [Field E] [Field M] [Algebra L E] [Algebra L M]
  {d : ℕ}

noncomputable def ratios (f : Fin d → E) (i : Fin d) : Fin d → E :=
  fun t => f t / f i

theorem unit (f : Fin d → E) (i : Fin d) (hi : f i ≠ 0) : ratios f i i = 1 :=
  div_self hi

theorem pull (f : Fin d → E) (i : Fin d) (p : MvPolynomial (Fin d) L)
    {m : ℕ} (hp : p.IsHomogeneous m) :
    aeval (ratios f i) p = (f i)⁻¹ ^ m * aeval f p := by
  have eq : ratios f i = (f i)⁻¹ • f := by
    funext t
    change f t / f i = (f i)⁻¹ * f t
    rw [div_eq_mul_inv, mul_comm]
  rw [eq, GeomGenericIterate.aeval_smul hp]

def Homogeneous (S : Set (NormalPoint L d)) (f : Fin d → E) : Prop :=
  ∀ (p : MvPolynomial (Fin d) L) (n : ℕ), p.IsHomogeneous n →
    (aeval f p = 0 ↔ ∀ z ∈ S, eval z.val p = 0)

theorem change_chart (S : Set (NormalPoint L d)) (f : Fin d → E)
    (h : Homogeneous S f) (φ : E →ₐ[L] E) (i : Fin d) (hi : f i ≠ 0) :
    Homogeneous S (ratios (fun t => φ (f t)) i) := by
  intro p n hp
  have hne := (map_ne_zero_iff φ φ.injective).mpr hi
  rw [pull _ _ _ hp, mul_eq_zero, or_iff_right (pow_ne_zero n (inv_ne_zero hne)),
      ← comp_aeval_apply f φ, map_eq_zero_iff φ φ.injective, h p n hp]

theorem nonzero (S : Set (NormalPoint L d)) (f : Fin d → E)
    (h : Homogeneous S f) (i : Fin d) (hi : ∃ z ∈ S, z.val i ≠ 0) :
    f i ≠ 0 := by
  obtain ⟨z,hz,hn⟩ := hi
  intro he
  have hv := (h (X i) 1 (isHomogeneous_X L i)).mp (by rw [aeval_X, he]) z hz
  rw [eval_X] at hv
  exact hn hv

theorem source (S : Set (NormalPoint L d)) (x : Fin d → E)
    (h : Homogeneous S x) (i : Fin d) (hi : x i = 1)
    (U : Set (NormalPoint L d)) (sub : U ⊆ S) (hu : ∀ z ∈ U, z.val i = 1)
    (u : Fin d → M)
    (rel : ∀ p : MvPolynomial (Fin d) L, aeval u p = 0 ↔ ∀ z : U, eval z.val.val p = 0) :
    ∀ p : MvPolynomial (Fin d) L, aeval x p = 0 → aeval u p = 0 := by
  intro p hp
  obtain ⟨n,q,hq,eq,eq'⟩ := GeomGenericCone.unit_form E i p
  apply (rel p).mpr
  intro z
  rw [← eq _ (hu z.val z.property)]
  exact (h q n hq).mp ((eq' x hi).trans hp) _ (sub z.property)

theorem generic_relations (f : Fin d → E) (φ : E →ₐ[L] E)
    (i j : Fin d) (hj : f j ≠ 0) (P : Fin d → MvPolynomial (Fin d) L)
    {m : ℕ} (hp : ∀ t, (P t).IsHomogeneous m)
    (a : E) (he : ∀ t, aeval f (P t) = a * φ (f t)) :
    ∀ t, aeval (ratios f i) (P t) =
      aeval (ratios f i) (P j) * ratios (fun l => φ (f l)) j t := by
  intro t
  have hne := (map_ne_zero_iff φ φ.injective).mpr hj
  rw [pull _ _ _ (hp t), pull _ _ _ (hp j), he t, he j, ratios]
  rw [mul_assoc, mul_assoc a, mul_div_cancel₀ _ hne]

theorem generates (f : Fin d → E) (j₀ : Fin d) (hf : f j₀ = 1)
    (gen : IntermediateField.adjoin L (Set.range f) = ⊤)
    (i : Fin d) (hi : f i ≠ 0) :
    IntermediateField.adjoin L (Set.range (ratios f i)) = ⊤ := by
  refine (GeomAffineRatios.adjoin_ratios f j₀ hf gen (1 : E →ₐ[L] E) i hi).trans ?_
  exact top_unique (fun z _ => ⟨z, rfl⟩)

end Q476.GeomUnitGeneric

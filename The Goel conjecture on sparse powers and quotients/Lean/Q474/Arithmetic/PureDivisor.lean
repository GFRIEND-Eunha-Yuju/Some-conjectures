import Q474.Arithmetic.HadamardBound

namespace Q474.Arithmetic
open Q474.Geometry MonoidAlgebra
open scoped Classical
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι]
local notation "Λ" => Multiplicative (ι → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ
local notation "L" => AddMonoidAlgebra K (Option ι → ℤ)

theorem shifted_support_le (x : L) (d : ℕ) :
    ((x * torusEmbed (clockElement K ι) ^ d).coeff.support.image (fun w => w ∘ some)) ⊆
      x.coeff.support.image (fun w => w ∘ some) := by
  rintro _ hu
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  rw [torusEmbed_clock,AddMonoidAlgebra.single_pow,one_pow]
  rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum,Finset.sum_mul]
  have hzero (u) (hu : u ∈ x.coeff.support) :
      (AddMonoidAlgebra.single u (x.coeff u) *
        AddMonoidAlgebra.single (d • Pi.basisFun ℤ (Option ι) none) 1).coeff w = 0 := by
    rw [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_single]
    apply Finsupp.single_eq_of_ne
    intro he
    apply hn
    refine Finset.mem_image.mpr ⟨u,hu,?_⟩
    funext i
    have h : w = u + d • Pi.basisFun ℤ (Option ι) none := he
    simp [h]
  change (@AddMonoidAlgebra.coeffAddEquiv K (Option ι → ℤ) _ (∑ u ∈ x.coeff.support,
    AddMonoidAlgebra.single u (x.coeff u) *
      AddMonoidAlgebra.single (d • Pi.basisFun ℤ (Option ι) none) 1)) w = 0
  rw [map_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero hzero

theorem pure_divisor_lift (x : L) (hx : x ≠ 0)
    (hs : ¬ 1 < (x.coeff.support.image (fun w => w ∘ some)).card) :
    ∃ c : Polynomial K, c ≠ 0 ∧ x ∣ torusEmbed (single (1 : Λ) c) := by
  obtain ⟨d,p,hp⟩ := torusEmbed_den x
  have hu : IsUnit (torusEmbed (clockElement K ι)) := by
    rw [torusEmbed_clock]
    exact (torusMonomial K (Pi.basisFun ℤ (Option ι) none)).isUnit
  have hn : p ≠ 0 := fun h => mul_ne_zero hx (hu.pow d).ne_zero (by rw [hp,h,map_zero])
  have hcard : ¬ 1 < p.coeff.support.card := by
    intro h
    have hf := Counter.torusEmbed_genuine p h
    rw [← hp] at hf
    exact hs (hf.trans_le (Finset.card_le_card (shifted_support_le x d)))
  have hpos : 0 < p.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (fun h => hn (coeff_eq_zero.mp h)))
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show p.coeff.support.card = 1 by omega)
  have he : p = single b (p.coeff b) := by
    conv => lhs; rw [← sum_coeff_single p,Finsupp.sum,hb,Finset.sum_singleton]
  refine ⟨p.coeff b,Finsupp.mem_support_iff.mp (by rw [hb]; simp),?_⟩
  have hd : x ∣ torusEmbed p := ⟨_,hp.symm⟩
  apply hd.trans
  apply map_dvd
  refine ⟨single b⁻¹ 1,?_⟩
  conv => rhs; lhs; rw [he]
  rw [single_mul_single,mul_inv_cancel,mul_one]

end
end Q474.Arithmetic



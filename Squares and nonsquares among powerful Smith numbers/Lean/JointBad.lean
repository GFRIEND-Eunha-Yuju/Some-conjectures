import Mathlib

namespace Smith
open Finset

def Safe (c K Q X Y Z D : ℕ) : Prop :=
  X%Q+Y+D+4<Q ∧ (X+Z)%Q+Y+D+4<Q ∧
  c*X%Q+c*(Y+D+4)<Q ∧ c*(X+Z)%Q+c*(Y+D+4)<Q ∧
  c*X%K+4*c<K ∧ c*(X+Y)%K+4*c<K

instance (c K Q X Y Z D : ℕ) : Decidable (Safe c K Q X Y Z D) := by
  unfold Safe
  infer_instance

private lemma count_residues (c K Q A T : ℕ)
    (hK : 0<K) (hQ : 0<Q) (hd : K∣Q) (hc : Nat.Coprime c Q) :
    (((range Q).filter (fun X => ¬ c*(X+A)%K+T<K)).card : ℝ)
      ≤ Q * (T:ℝ) / K := by
  let f (X : ℕ) := (c*(X+A)%Q / K, c*(X+A)%K)
  have bound : ((range Q).filter (fun X => ¬ c*(X+A)%K+T<K)).card ≤
      ((range (Q/K)) ×ˢ (Ico (K-T) K)).card := by
    apply card_le_card_of_injOn f
    · intro X hX
      have h := (mem_filter.mp hX).2
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        change c*(X+A)%Q / K < Q/K
        rw [Nat.div_lt_iff_lt_mul hK, Nat.div_mul_cancel hd]
        exact Nat.mod_lt _ hQ
      · exact mem_Ico.mpr ⟨by change K-T ≤ c*(X+A)%K; omega, Nat.mod_lt _ hK⟩
    · intro X hx Y hy e
      have ex := (mem_range.mp (mem_filter.mp hx).1)
      have ey := (mem_range.mp (mem_filter.mp hy).1)
      have eqdiv : c*(X+A)%Q / K = c*(Y+A)%Q / K := congrArg Prod.fst e
      have eqmod : c*(X+A)%K = c*(Y+A)%K := congrArg Prod.snd e
      have hmul : c*(X+A) ≡ c*(Y+A) [MOD Q] := by
        change c*(X+A)%Q = c*(Y+A)%Q
        calc
          _ = c*(X+A)%K + K * (c*(X+A)%Q/K) := by
            simpa only [Nat.mod_mod_of_dvd _ hd] using (Nat.mod_add_div (c*(X+A)%Q) K).symm
          _ = c*(Y+A)%K + K * (c*(Y+A)%Q/K) := by rw [eqdiv,eqmod]
          _ = _ := by
            simpa only [Nat.mod_mod_of_dvd _ hd] using Nat.mod_add_div (c*(Y+A)%Q) K
      have ha : X+A ≡ Y+A [MOD Q] := Nat.ModEq.cancel_left_of_coprime hc.symm hmul
      have hxy : X ≡ Y [MOD Q] := Nat.ModEq.add_right_cancel' A ha
      change X%Q=Y%Q at hxy
      simpa only [Nat.mod_eq_of_lt ex, Nat.mod_eq_of_lt ey] using hxy
  rw [card_product, card_range, Nat.card_Ico] at bound
  apply (le_div_iff₀ (by exact_mod_cast hK : (0:ℝ)<K)).mpr
  have h : ((range Q).filter (fun X => ¬ c*(X+A)%K+T<K)).card * K ≤ Q * T := by
    apply (Nat.mul_le_mul_right K bound).trans
    rw [mul_right_comm, Nat.div_mul_cancel hd]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast h

private lemma count_pair (Q : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    (((range Q).filter (fun X => ¬ (p X ∧ q X))).card : ℝ) ≤
      (((range Q).filter (fun X => ¬ p X)).card : ℝ) +
      (((range Q).filter (fun X => ¬ q X)).card : ℝ) := by
  have h : ((range Q).filter (fun X => ¬ (p X ∧ q X))) ⊆
      ((range Q).filter (fun X => ¬ p X)) ∪ ((range Q).filter (fun X => ¬ q X)) := by
    intro X
    simp only [mem_union, mem_filter]
    tauto
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem joint_bad (c K Q Y Z D : ℕ) (hK : 0<K) (hQ : 0<Q) (hd : K∣Q) (hc : Nat.Coprime c Q) :
    (((Finset.range Q).filter (fun X => ¬Safe c K Q X Y Z D)).card : ℝ) / Q ≤
      2*(c+1:ℝ)*((Y:ℝ)+D+4)/Q + 8*c/(K:ℝ) := by
  have high (b A T : ℕ) (hb : Nat.Coprime b Q) :
      (((range Q).filter (fun X => ¬ b*(X+A)%Q+T<Q)).card : ℝ) ≤ (T:ℝ) := by
    apply (count_residues b Q Q A T hQ hQ dvd_rfl hb).trans
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : (Q:ℝ) ≠ 0)]
  have base := high 1 0 (Y+D+4) (Nat.coprime_one_left _)
  have shifted := high 1 Z (Y+D+4) (Nat.coprime_one_left _)
  have mult := high c 0 (c*(Y+D+4)) hc
  have shiftmult := high c Z (c*(Y+D+4)) hc
  have low := count_residues c K Q 0 (4*c) hK hQ hd hc
  have shiftlow := count_residues c K Q Y (4*c) hK hQ hd hc
  simp only [Nat.add_zero, one_mul, ← Nat.add_assoc] at base shifted mult low
  push_cast at base shifted mult shiftmult low shiftlow
  unfold Safe
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Q)).mpr
  refine ((count_pair Q _ _).trans (add_le_add base
    ((count_pair Q _ _).trans (add_le_add shifted
    ((count_pair Q _ _).trans (add_le_add mult
    ((count_pair Q _ _).trans (add_le_add shiftmult
    ((count_pair Q _ _).trans (add_le_add low shiftlow)))))))))).trans ?_
  field_simp
  ring_nf
  exact le_rfl

end Smith
import Q474.Arithmetic.SimplePrimeTail
import Q474.Arithmetic.CodedPower
import Q474.Decision.PowerCoordinates

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode
open scoped Classical NumberField
variable {K : Type} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {d : ℕ}
  {L : List (List Code × Code)} {terms : List (List K × K)}

set_option maxHeartbeats 1800000 in
theorem pisot_classes (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) (hsimple : ∀ t ∈ terms, t.1.length ≤ 1) :
    ∃ M : ℕ, ∀ r < autoStep rel d,
      (∃ b : ℕ → K, SimpleRepresentation b ∧
        ∀ m, b m ^ d = seriesValue terms (autoStep rel d * m + r)) ∨
      ∀ m, (∃ y : K, y ^ d = seriesValue terms (autoStep rel d * m + r)) → m < M := by
  obtain ⟨t,_,k,y,_,hinj,hind,hlift,he⟩ := powerCoordinates_correct hgen ha hr hd h hne hsimple
  have hχ (b : Multiplicative (Fin k → ℤ)) :
      (basisCharacter y b : K) = ∏ j, (y j : K) ^ b.toAdd j := by
    change ((groupWord y b.toAdd : Kˣ) : K) = _
    rw [groupWord, Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
  have hc (r : Fin (autoStep rel d)) : ∃ B : ℕ,
      (∃ b : ℕ → K, SimpleRepresentation b ∧
        ∀ m, b m ^ d = seriesValue terms (autoStep rel d * m + r.val)) ∨
      ∀ m, (∃ y : K, y ^ d = seriesValue terms (autoStep rel d * m + r.val)) → m < B := by
    rcases pisot_class_bound (fun i => (y i : K)) (fun i => (y i).ne_zero) hind
      (basisCharacter y) hχ hinj _ d hd (autoStep_spec hgen hr hd).2.1 hlift
      (codedPower k r.val t.1.1 t.2 terms) (seriesValue terms) r.val (he r.val)
      with hb | ⟨B,hB⟩
    · exact ⟨0,Or.inl hb⟩
    · exact ⟨B,Or.inr hB⟩
  choose b hb using hc
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  refine ⟨M,fun r hr => ?_⟩
  rcases hb ⟨r,hr⟩ with hh | hh
  · exact Or.inl hh
  · exact Or.inr fun m hm => (hh m hm).trans_le (hM (Set.mem_range_self (f := b) ⟨r,hr⟩))

theorem pisot_report_exists (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) (hsimple : ∀ t ∈ terms, t.1.length ≤ 1) :
    ∃ cs : List ℕ,
      let v : SteppedPower := (rel,d,[],cs,L)
      (∀ n, (n ∈ (steppedPowerReport v).2.1 ∨
        ∃ r ∈ (steppedPowerReport v).2.2, ∃ m, n = r + autoStep rel d * m) ↔
          ∃ y : K, y ^ d = seriesValue terms n) ∧
      (∀ n, (steppedPowerReport v).1 < n →
        ((∃ y : K, y ^ d = seriesValue terms n) ↔
          ∃ r ∈ (steppedPowerReport v).2.2, ∃ m, n = r + autoStep rel d * m)) ∧
      (∀ r ∈ (steppedPowerReport v).2.2, ∃ b : ℕ → K, SimpleRepresentation b ∧
        ∀ m, b m ^ d = seriesValue terms (autoStep rel d * m + r)) := by
  obtain ⟨M,hM⟩ := pisot_classes hgen ha hr hd h hne hsimple
  let cs := List.replicate (autoStep rel d) M
  let p : PowerData (rel,d,[],cs,L) := {
    K := K, a := a, F := terms, hgen := hgen, ha := ha, hr := hr, hf := h, hd := hd
    classes := by
      intro r hr'
      rcases hM r hr' with hb | hb
      · exact Or.inl hb
      right
      intro m hm
      have ht : cs.getD r 0 = M := by
        simp [cs, List.getD_eq_getElem?_getD, hr']
      have hlt := hb m hm
      change m < cutoff (([] : List ℕ).getD r 0) (cs.getD r 0) + 1
      rw [ht,cutoff]
      omega }
  exact ⟨cs,p.report,p.threshold,p.full⟩

end Q474.Arithmetic.StackField

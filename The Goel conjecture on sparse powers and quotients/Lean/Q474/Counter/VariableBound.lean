import Q474.Counter.BasisTransport
import Q474.Counter.VariableRecurrence
import Q474.Counter.SquarefreePrime

/-! An exponent-independent cutoff from the recurrence alone. -/

open Filter Polynomial NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Q474.Counter

variable {K : Type} [Field K] [NumberField K]

set_option synthInstance.maxSize 1800 in
theorem powered_form_prime_tail {ι : Type} [Fintype ι] (b : ι → Kˣ)
    (w : ℕ) (hw : 0 < w) (hkill : ∀ y : Kˣ, IsOfFinOrder y → y ^ w = 1)
    (F : AddMonoidAlgebra K (Additive (powerGroup b w))) (hs : Squarefree F)
    (hc : 1 < F.coeff.support.card) :
    ∀ᶠ m : ℕ in atTop, ∃ v : FinPlace K,
      (placeOrder v K).ord (rootEval (powerGroup b w).subtype m F) = 1 := by
  letI : Group.FG (powerGroup b w) := Group.fg_iff.mpr
    ⟨Set.range (powerGenerator b w), powerGroup_generated b w, Set.finite_range _⟩
  letI : IsMulTorsionFree (powerGroup b w) :=
    .of_not_isOfFinOrder fun x hx hfin => hx (powerGroup_torsionFree b w hw hkill x hfin)
  letI : Module.Finite ℤ (Additive (powerGroup b w)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨k,B⟩ : Σ k : ℕ, Module.Basis (Fin k) ℤ (Additive (powerGroup b w)) :=
    Module.basisOfFiniteTypeTorsionFree'
  obtain ⟨g,χ,P,hg,hχ,hi,hp,hcard,he⟩ :=
    transport_form B (powerGroup b w).subtype Subtype.val_injective F hs hc
  have h := squarefree_prime_tail g hg (independent_of_injective g χ hχ hi) χ hχ hi P hp hcard
  simpa only [he] using h

variable {f : ℚ[X]} [IsSplittingField ℚ K f]

set_option synthInstance.maxSize 1800 in
set_option maxHeartbeats 1800000 in
theorem variable_recurrence_bound (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (u : ℕ → ℤ) (hu : ∃ n, u n ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0) :
    ∃ M : ℕ, (∀ n, M ≤ n → HasSimplePrime (u n)) ∧
      ∀ n, n ∈ powerIndices u M ↔ IsPerfectPower (u n) := by
  let b := splittingRootUnit (K := K) hf hd
  let w := NumberField.Units.torsionOrder K
  have hw : 0 < w := NumberField.Units.torsionOrder_pos K
  obtain ⟨F,hF,_⟩ := variable_recurrence hf hd hnt u hu hrec
  have hclass (r : Fin w) : ∃ t : ℕ, ∀ m : ℕ, t ≤ m → HasSimplePrime (u (w * m + r.val)) := by
    obtain ⟨hc,hs,he⟩ := hF r
    have hh := powered_form_prime_tail b w hw (torsionOrder_kills (K := K)) (F r) hs
      (by rw [hc]; exact hd)
    obtain ⟨t,ht⟩ := eventually_atTop.1 hh
    refine ⟨t,fun m hm => ?_⟩
    obtain ⟨v,hv⟩ := ht m hm
    apply exists_prime_dvd_once_of_placeOrder (K := K) v
    rw [← he]
    exact hv
  choose first hfirst using hclass
  exact ⟨variableCutoff first, hasSimplePrime_after_cutoff u hw first hfirst,
    variable_indices_exact u hw first hfirst⟩

end Q474.Counter

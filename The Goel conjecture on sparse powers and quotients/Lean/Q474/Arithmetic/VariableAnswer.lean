import Q474.Arithmetic.VariableCut
import Q474.Arithmetic.VariableBasis
import Q474.Arithmetic.UniformPair
import Q474.Counter.Variable
import Q474.Counter.ConcreteOrder
import Q474.Arithmetic.PowerPresentation
import Q474.Arithmetic.OrbitPowerCut

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

open Q474.Counter Polynomial OAI.NumberTheory.Transcendence.Arith
open scoped NumberField

def VariableClass {u : PisotInput} (p : PowerInstance u) (r B : ℕ) : Prop :=
  ∀ m > B, ∃ v : FinPlace p.K, (placeOrder v p.K).ord
    (seriesValue p.F (autoStep u.1 u.2.1 * m + r)) = 1

def VariableSpec {u : PisotInput} (p : PowerInstance u) : Prop :=
  Normal ℚ p.K ∧ ∃ f : ℚ[X], Irreducible f ∧
    (∀ i, (f.map (algebraMap ℚ p.K)).IsRoot (termUnit p.F p.hne i : p.K)) ∧
    (∀ x : p.K, (f.map (algebraMap ℚ p.K)).IsRoot x →
      ∃ i, (termUnit p.F p.hne i : p.K) = x) ∧
    (∀ i j, i ≠ j → ¬ IsOfFinOrder (termUnit p.F p.hne i / termUnit p.F p.hne j)) ∧
    1 < p.F.length ∧
    ∀ i : Fin p.F.length, Q474.Decision.horner 0 (p.F.get i).1 ≠ 0

set_option maxHeartbeats 4000000 in
theorem effective_variable_classes (hcut : EffectiveTorusPrime) :
    Can (INPUT u : PisotInput, ALL (p : PowerInstance u) (_ : VariableSpec p),
      FIND bs : List ℕ, List.Forall₂ (VariableClass p) (List.range (autoStep u.1 u.2.1)) bs) := by
  have hsolve := effective_variable_cut hcut
  eff_intro u p hspec
  let : ERep p.K := fieldRep p.a
  eff_have : fieldOps p.K
  · eff_apply effective_ops p.K p.a
  eff_have : decEqE p.K
  · eff_apply effective_decEq p.K p.a u.1 p.hr
    eff
  eff_have : getE p.a
  · eff_apply effective_read p.K p.a [0] _ (gen p.a)
    eff
  eff_have : enumerate p.K
  · eff_apply effective_enumeration p.K p.a u.1 p.hgen p.hr <;> eff
  eff_have : enumField p.K
  · unfold enumField
    eff_split
    · eff
    eff_split <;> eff
  eff_have : getE p.F
  · eff_apply effective_read_series p.K p.a u.2.2 _ p.hf
    eff
  eff_have : getE (autoStep u.1 u.2.1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_obtain t ht := effective_power_coordinates u p
  · eff
  obtain ⟨hnorm,f,hf,hb,hall,hnt,hcard,hc⟩ := hspec
  obtain ⟨s,hs,k,y,hy,hbas,hrows,hind⟩ := originalCoordinates_correct
    p.hgen p.ha p.hr p.hd p.hf p.hne
  have hst : s = t := Part.some_inj.mp (hs.symm.trans ht)
  subst s
  have hk : t.1.2.length = k := by simpa using congrArg List.length hy
  subst k
  have hinj := basisCharacter_injective hbas
  have hχ (b : Multiplicative (Fin t.1.2.length → ℤ)) :
      (basisCharacter y b : p.K) = ∏ j, (y j : p.K) ^ b.toAdd j := by
    change ((groupWord y b.toAdd : p.Kˣ) : p.K) = _
    rw [groupWord,Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
  eff_have : getE (fun i => (y i : p.K))
  · eff_intro i
    have ht' : (y i : p.K) = Rational.eval p.a (t.1.2.get i) := by
      have h := congrArg (fun l : List p.K => l[i.val]?) hy
      simpa [List.getElem?_eq_getElem,i.isLt] using h.symm
    rw [ht']
    eff_apply effective_rational_eval p.K p.a _ <;> eff
  eff_apply can_list_choose ℕ ℕ (VariableClass p) (List.range (autoStep u.1 u.2.1))
  · eff
  eff_intro r hr
  let x := powerPolynomial t.1.2.length r t.1.1 t.2 p.F
  eff_have : getE x
  · eff_apply effective_powerPolynomial p.K _ _ _ _ _ <;> eff
  have hx (m : ℕ) : seriesValue p.F (autoStep u.1 u.2.1 * m + r) =
      orbitPower (basisCharacter y) x m := by
    unfold orbitPower x
    rw [powerPolynomial_eq]
    exact (eval_codedPower y _ r _ m _ p.F p.hne p.hsimple hrows).symm
  have hsq := variable_powerPolynomial p.hne hf hb hall hnt hcard hc
    (autoStep_spec p.hgen p.hr p.hd).1 hbas hrows r
  eff_obtain B hB := hsolve (Fin t.1.2.length) p.K p.a u.1
    (fun i => (y i : p.K)) x p.hgen p.ha p.hr
    (fun i => (y i).ne_zero) hind (basisCharacter y) hχ hinj
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use B
  · eff
  intro m hm
  rw [hx]
  exact hB hsq.1 hsq.2 m hm

theorem effective_variable_bound (hcut : EffectiveTorusPrime) :
    Can (INPUT u : PisotInput, ALL (p : PowerInstance u) (_ : VariableSpec p)
      (seq : ℕ → ℤ) (_ : ∀ n, seriesValue p.F n = (seq n : p.K)),
      FIND B : ℕ, ∀ n ≥ B, HasSimplePrime (seq n)) := by
  have solve := effective_variable_classes hcut
  eff_intro u p hp seq he
  eff_obtain bs hbs := solve u p hp
  · eff
  let w := autoStep u.1 u.2.1
  have hw : 0 < w := (autoStep_spec p.hgen p.hr p.hd).1
  eff_have : getE w
  · unfold w autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_use (w * (bs.sum + 1))
  · eff [effective_cut_sum]
  intro n hn
  have hm : bs.sum + 1 ≤ n / w := (Nat.le_div_iff_mul_le hw).mpr
    ((Nat.mul_comm _ w).le.trans hn)
  have hr : n % w < (List.range w).length := by simpa using Nat.mod_lt n hw
  have hl : n % w < bs.length := hbs.length_eq ▸ hr
  have hh : VariableClass p (n % w) bs[n % w] := by
    simpa using (List.forall₂_iff_get.mp hbs).2 (n % w) hr hl
  obtain ⟨v,hv⟩ := hh (n / w) (lt_of_lt_of_le
    (Nat.lt_succ_of_le (cut_sum_le (List.getElem_mem hl))) hm)
  change (placeOrder v p.K).ord (seriesValue p.F (w * (n / w) + n % w)) = 1 at hv
  rw [Nat.div_add_mod, he] at hv
  exact exists_prime_dvd_once_of_placeOrder (K := p.K) v hv

end
end Q474.Arithmetic.StackField


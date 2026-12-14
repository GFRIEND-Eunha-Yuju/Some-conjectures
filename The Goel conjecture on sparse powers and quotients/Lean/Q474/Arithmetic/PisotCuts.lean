import Q474.Arithmetic.PowerPresentation
import Q474.Arithmetic.OrbitPowerCut

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open scoped Classical
noncomputable section

def ClassCut {u : PisotInput} (p : PowerInstance u) (r B : ℕ) : Prop :=
  PowerCut (fun m => seriesValue p.F (autoStep u.1 u.2.1 * m + r)) u.2.1 B

set_option maxHeartbeats 4000000 in
theorem effective_Pisot_cuts (hcut : EffectiveTorusPrime) :
    Can (INPUT u : PisotInput, ALL p : PowerInstance u,
      FIND bs : List ℕ, List.Forall₂ (ClassCut p) (List.range (autoStep u.1 u.2.1)) bs) := by
  have hsolve := effective_orbit_power_cut hcut
  eff_intro u p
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
  obtain ⟨y,hy,hinj,hind,hlift,he⟩ := p.coordinates ht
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
  eff_apply can_list_choose ℕ ℕ (ClassCut p) (List.range (autoStep u.1 u.2.1))
  · eff
  eff_intro r hr
  let x := powerPolynomial t.1.2.length r t.1.1 t.2 p.F
  eff_have : getE x
  · eff_apply effective_powerPolynomial p.K _ _ _ _ _ <;> eff
  have hx : (fun m => seriesValue p.F (autoStep u.1 u.2.1 * m + r)) =
      orbitPower (basisCharacter y) x := funext fun m => (he r m).symm
  unfold ClassCut
  rw [hx]

  eff_apply hsolve (Fin t.1.2.length) p.K p.a u.1
    (fun i => (y i : p.K)) u.2.1 (autoStep u.1 u.2.1) x p.hgen p.ha p.hr
    (fun i => (y i).ne_zero) hind (basisCharacter y) hχ hinj hlift p.hd
    (autoStep_spec p.hgen p.hr p.hd).2.1 <;> eff

end
end Q474.Arithmetic.StackField



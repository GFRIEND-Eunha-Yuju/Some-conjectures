import DengWeightStalk
import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf

/-! # Divisibility of holomorphic germs from a bound off an SNC divisor

The quotient is used only on the complement. Applying SNC removal with
exponent zero extends it through the crossing, even if the denominator
vanishes at the centre. -/

open Filter Topology AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active.Deng

variable {Y : SchFT ℂ} {E : Set Y.X} {x : Y.ratPt} {f g : Y.ratPt → ℂ}

/-- The bounded punctured quotient gives a unique factor in the local ring. -/
theorem existsUnique_germ_factor_of_punct_bound (hE : SNC Y.π E)
    (hf : HolAt f x) (hg : HolAt g x)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punct E x,
      g p.val ≠ 0 ∧ ‖f p.val‖ ≤ C * ‖g p.val‖) :
    ∃! a : (HolSheaf Y.ratPt) x, HolSheaf.germ f x = HolSheaf.germ g x * a := by
  obtain ⟨C, hC, hb⟩ := h
  let q (p : OffOn E Set.univ) := f p.val.val / g p.val.val
  have hv := punctOn_val E x Set.univ
  have ht := (punct_nhds E x).comp hv
  have hb' := hv.eventually hb
  have hq : ∀ᶠ p in punctOn E x Set.univ, HolAt q p := by
    filter_upwards [ht.eventually hf.eventually, ht.eventually hg.eventually, hb']
      with p hfp hgp hp
    exact (hfp.div hgp hp.1).comp (hol_val_val p)
  have he := existsUnique_offOn_snc hE isOpen_univ (Set.mem_univ x) hq (by
    intro _
    refine ⟨0, C, zero_lt_one, hC, ?_⟩
    filter_upwards [hb'] with p hp
    simp only [q, norm_div, neg_zero, Real.rpow_zero, mul_one]
    exact (div_le_iff₀ (norm_pos_iff.mpr hp.1)).mpr hp.2)
  have hres (u v : HolOs x) : u = v ↔
      ∀ᶠ p in punctOn E x Set.univ, u.rep p.val.val = v.rep p.val.val :=
    (punctureHom_injective hE isOpen_univ (Set.mem_univ x)).eq_iff.symm.trans Germ.coe_eq
  change ∃! a : HolOs x, holGerm x f = holGerm x g * a
  refine (existsUnique_congr fun a : HolOs x ↦ ?_).mpr he
  have hm : holGerm x (fun y ↦ g y * a.rep y) = holGerm x g * a := by
    rw [holGerm_mul hg a.holAt_rep, HolOs.holGerm_rep]
  rw [← hm, hres]
  apply eventually_congr
  filter_upwards [ht.eventually (rep_holGerm hf), ht.eventually (rep_holGerm (hg.mul a.holAt_rep)),
    hb'] with p hfp hmp hp
  change _ ↔ a.rep p.val.val = f p.val.val / g p.val.val
  simp only [Function.comp_apply] at hfp hmp
  rw [hfp, hmp, eq_div_iff hp.1, mul_comm (a.rep p.val.val)]
  exact eq_comm

/-- Holomorphic divisibility follows from domination on the punctured germ.
Neither a chosen equation of the boundary nor a nonzero value at `x` is needed. -/
theorem germ_dvd_of_punct_bound (hE : SNC Y.π E) (hf : HolAt f x) (hg : HolAt g x)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punct E x,
      g p.val ≠ 0 ∧ ‖f p.val‖ ≤ C * ‖g p.val‖) :
    HolSheaf.germ g x ∣ HolSheaf.germ f x :=
  (existsUnique_germ_factor_of_punct_bound hE hf hg h).exists

#print axioms existsUnique_germ_factor_of_punct_bound
#print axioms germ_dvd_of_punct_bound

end Positive.Active.Deng

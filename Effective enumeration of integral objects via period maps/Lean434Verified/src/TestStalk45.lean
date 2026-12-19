import TestUnitClass45

/-! Detect a strict drop in sections at the generic stalk of a Cartier test. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.Stalk45

attribute [local instance] Numerical.Test.integral Numerical.Test.closed
variable {X : Scheme.{0}} {t u : Numerical.Test X} {B D L : X.Line} {s d a : X.Raw}

/-- Divisibility at the generic stalk kills the restriction on the integral test. -/
theorem rawMap_eq_zero_of_generic_dvd (hc : Cut t.i B s) (ha : L.Reg a)
    (h : s (t.i (genericPoint t.C)) ∣ a (t.i (genericPoint t.C))) :
    t.i.rawMap a = 0 := by
  rw [← Ideal.mem_span_singleton, ← hc.stalk, t.i.stalk_ker] at h
  by_contra hn
  exact (reg_ne_zero_iff (ha.pull t.i) (genericPoint t.C)).mp hn h

/-- If every section is divisible to order `m` at the generic point, removing
the test `m` times preserves the dimension of global sections. -/
theorem hd_div_pow_eq_of_generic_dvd (π : X ⟶ Sp ℂ) (hc : Cut t.i B s) {m : ℕ}
    (h : ∀ a : X.Raw, L.Reg a → s (t.i (genericPoint t.C)) ^ m ∣ a (t.i (genericPoint t.C))) :
    hd π (L / B ^ m) = hd π L := by
  induction m generalizing L with
  | zero => simp
  | succ m ih =>
    let x := t.i (genericPoint t.C)
    have hz (a : X.Raw) (ha : L.Reg a) : t.i.rawMap a = 0 :=
      rawMap_eq_zero_of_generic_dvd hc ha
        ((dvd_pow_self (s x) (Nat.succ_ne_zero m)).trans (h a ha))
    rw [pow_succ', ← div_div]
    refine (ih (L := L / B) ?_).trans (UnitClass45.hd_div_of_restriction_zero π hc hz)
    intro b hb
    have hs : L.Reg (s * b) := by simpa only [mul_div_cancel] using hc.reg.mul hb
    have hd : s x ^ (m + 1) ∣ s x * b x := h _ hs
    rw [pow_succ'] at hd
    obtain ⟨c, he⟩ := hd
    exact ⟨c, (hc.regular x).left (he.trans (mul_assoc _ _ _))⟩

/-- A strict drop gives a section not divisible by the indicated power. -/
theorem exists_not_dvd_of_hd_lt (π : X ⟶ Sp ℂ) (hc : Cut t.i B s) {m : ℕ}
    (hlt : hd π (L / B ^ m) < hd π L) :
    ∃ a : X.Raw, L.Reg a ∧ ¬ s (t.i (genericPoint t.C)) ^ m ∣ a (t.i (genericPoint t.C)) := by
  by_contra! h
  exact hlt.ne (hd_div_pow_eq_of_generic_dvd π hc h)

/-- If the first test lies in the second, the first equation divides the
second at every stalk. In particular this applies to equal images. -/
theorem cut_dvd_of_range_subset (hc : Cut t.i B s) (hu : Cut u.i D d)
    (h : Set.range t.i ⊆ Set.range u.i) (x : X) : s x ∣ d x := by
  have hz : t.i.rawMap d = 0 := by
    by_contra hn
    have he := gen_unit_of_ne (hu.reg.pull t.i) hn
    exact (hu.unit_iff _).mp ((t.i.isUnit_rawMap d _).mp he) (h (Set.mem_range_self _))
  obtain ⟨b, _, he⟩ := Surface44.divide_section hc hu.reg hz
  exact ⟨b x, congrFun he x⟩

/-- Compare the two equations at the second generic point without identifying
the two source curves. -/
theorem cut_dvd_of_range_eq (hc : Cut t.i B s) (hu : Cut u.i D d)
    (h : Set.range t.i = Set.range u.i) :
    s (u.i (genericPoint u.C)) ∣ d (u.i (genericPoint u.C)) :=
  cut_dvd_of_range_subset hc hu h.le _

#print axioms rawMap_eq_zero_of_generic_dvd
#print axioms hd_div_pow_eq_of_generic_dvd
#print axioms exists_not_dvd_of_hd_lt
#print axioms cut_dvd_of_range_subset
#print axioms cut_dvd_of_range_eq

end Positive.Active.Deng.SatSingular.Stalk45
end

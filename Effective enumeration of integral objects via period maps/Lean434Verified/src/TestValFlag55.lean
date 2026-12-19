import TestGrowth55Order
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Prod.Lex

/-! Extend a flag order by one DVR step, using the residue of the unit after
removing the chosen uniformizer to its (possibly negative) integral power. -/

noncomputable section
open IsLocalRing IsDiscreteValuationRing
namespace Positive.Active.Deng.Growth55.FlagOrder
set_option autoImplicit false

variable {K R F G : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra K R]
  [AddCommGroup G] [LinearOrder G] {p : R}

namespace DVR

variable (F) in
private def term (p : R) (n : ℤ) (a : R) : F :=
  algebraMap R F a * algebraMap R F p ^ n

private theorem presentation (hp : Irreducible p) {x : F} (hx : x ≠ 0) :
    ∃ (n : ℤ) (a : R), residue R a ≠ 0 ∧ x = term F p n a := by
  obtain ⟨n,u,h⟩ := exists_units_eq_smul_zpow_of_irreducible hp hx
  refine ⟨n,u,(residue_ne_zero_iff_isUnit _).2 u.isUnit,?_⟩
  rw [h, Units.smul_def, Algebra.smul_def, term]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem map_ne (hp : Irreducible p) : algebraMap R F p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hp.ne_zero

private theorem term_ne (hp : Irreducible p) {n : ℤ} {a : R} (ha : residue R a ≠ 0) :
    term F p n a ≠ 0 :=
  mul_ne_zero (((residue_ne_zero_iff_isUnit _).1 ha).map (algebraMap R F)).ne_zero
    (zpow_ne_zero _ (map_ne hp))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem term_inj (hp : Irreducible p) {n : ℤ} {a b : R}
    (h : term F p n a = term F p n b) : a = b :=
  IsFractionRing.injective R F (mul_right_cancel₀ (zpow_ne_zero n (map_ne hp)) h)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem shift (hp : Irreducible p) (n : ℤ) (a : R) (k : ℕ) :
    term F p n (a * p ^ k) = term F p (n + k) a := by
  rw [term, term, map_mul, map_pow, zpow_add₀ (map_ne hp), zpow_natCast,
    mul_right_comm, mul_assoc]

/-- At a strictly lower exponent the coefficient reduces to zero. -/
private theorem lower (hp : Irreducible p) {n m : ℤ} (hn : n < m) (b : R) :
    ∃ c : R, residue R c = 0 ∧ term F p m b = term F p n c := by
  have hz : residue R p = 0 := by
    by_contra h
    exact hp.not_isUnit ((residue_ne_zero_iff_isUnit _).1 h)
  refine ⟨b * p ^ (m - n).toNat, ?_, ?_⟩
  · rw [map_mul, map_pow, hz, zero_pow (by omega : (m - n).toNat ≠ 0), mul_zero]
  · rw [shift hp, show n + ((m - n).toNat : ℤ) = m by omega]

private theorem unique (hp : Irreducible p) {n m : ℤ} {a b : R}
    (ha : residue R a ≠ 0) (hb : residue R b ≠ 0)
    (h : term F p n a = term F p m b) : n = m ∧ a = b := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · obtain ⟨c,hc,e⟩ := lower (F := F) hp hnm b
    exact (ha ((congrArg (residue R) (term_inj hp (h.trans e))).trans hc)).elim
  · exact ⟨rfl,term_inj hp h⟩
  · obtain ⟨c,hc,e⟩ := lower (F := F) hp hmn a
    exact (hb ((congrArg (residue R) (term_inj hp (h.symm.trans e))).trans hc)).elim

variable (v : FlagOrder K (ResidueField R) G) (hp : Irreducible p)

private def value (x : F) : ℤ ×ₗ G := by
  classical
  exact if hx : x = 0 then 0 else
    let h := presentation hp hx
    toLex (h.choose, v.ord (residue R h.choose_spec.choose))

private theorem value_term {n : ℤ} {a : R} (ha : residue R a ≠ 0) :
    value v hp (term F p n a) = toLex (n, v.ord (residue R a)) := by
  have hx : term F p n a ≠ 0 := term_ne hp ha
  let h := presentation hp hx
  obtain ⟨hn,hu⟩ := unique hp h.choose_spec.choose_spec.1 ha h.choose_spec.choose_spec.2.symm
  rw [value, dite_eq_right hx]
  change toLex (h.choose, v.ord (residue R h.choose_spec.choose)) = _
  rw [hu, hn]

private theorem value_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    value v hp (x * y) = value v hp x + value v hp y := by
  obtain ⟨n,a,ha,rfl⟩ := presentation hp hx
  obtain ⟨m,b,hb,rfl⟩ := presentation hp hy
  have hab : residue R (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
  have e : term F p n a * term F p m b = term F p (n + m) (a * b) := by
    unfold term
    rw [map_mul, zpow_add₀ (map_ne hp), mul_mul_mul_comm]
  rw [e, value_term v hp hab, value_term v hp ha, value_term v hp hb, map_mul, v.mul ha hb]
  rfl

private theorem value_add_same {n : ℤ} {a b : R} (ha : residue R a ≠ 0)
    (hs : residue R a + residue R b ≠ 0 ∧
      v.ord (residue R a + residue R b) = v.ord (residue R a)) :
    term F p n a + term F p n b ≠ 0 ∧
    value v hp (term F p n a + term F p n b) = value v hp (term F p n a) := by
  have hab : residue R (a + b) ≠ 0 := by rw [map_add]; exact hs.1
  have he : term F p n a + term F p n b = term F p n (a + b) := by
    unfold term
    rw [map_add, add_mul]
  rw [he, value_term v hp hab, value_term v hp ha, map_add, hs.2]
  exact ⟨term_ne hp hab,rfl⟩

private theorem value_add {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : value v hp x < value v hp y) : x + y ≠ 0 ∧ value v hp (x + y) = value v hp x := by
  obtain ⟨n,a,ha,rfl⟩ := presentation hp hx
  obtain ⟨m,b,hb,rfl⟩ := presentation hp hy
  rw [value_term v hp ha, value_term v hp hb, Prod.Lex.toLex_lt_toLex] at h
  change n < m ∨ n = m ∧ v.ord (residue R a) < v.ord (residue R b) at h
  rcases h with hnm | ⟨rfl,hlt⟩
  · obtain ⟨c,hc,e⟩ := lower (F := F) hp hnm b
    rw [e]
    apply value_add_same v hp ha
    rw [hc, add_zero]
    exact ⟨ha,rfl⟩
  · exact value_add_same v hp ha (v.add ha hb hlt)

/-- A vanishing residue either kills the term or raises its first coordinate. -/
private theorem value_jump (n : ℤ) (g : G) {a : R} (ha : residue R a = 0) :
    term F p n a = 0 ∨ toLex (n,g) < value v hp (term F p n a) := by
  by_cases hz : a = 0
  · left; rw [hz, term, map_zero, zero_mul]
  obtain ⟨k,u,rfl⟩ := eq_unit_mul_pow_irreducible hz hp
  have hu := (residue_ne_zero_iff_isUnit _).2 u.isUnit
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at ha
    exact hu ha
  right
  rw [shift hp, value_term v hp hu, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (show n < n + (k : ℤ) by omega)

variable [Algebra K F] [IsScalarTower K R F]

private theorem res_scal (c : K) :
    residue R (algebraMap K R c) = algebraMap K (ResidueField R) c := by
  rw [IsScalarTower.algebraMap_apply K R (ResidueField R), ResidueField.algebraMap_eq]

private theorem value_scal {c : K} (hc : c ≠ 0) : value v hp (algebraMap K F c) = 0 := by
  have h : residue R (algebraMap K R c) ≠ 0 := by
    rw [res_scal]
    exact (map_ne_zero_iff _ (algebraMap K (ResidueField R)).injective).2 hc
  have he : algebraMap K F c = term F p 0 (algebraMap K R c) := by
    rw [IsScalarTower.algebraMap_apply K R F, term, zpow_zero, mul_one]
  rw [he, value_term v hp h, res_scal, v.scal hc]
  rfl

private theorem value_cancel {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : value v hp x = value v hp y) :
    ∃ c : K, x - c • y = 0 ∨ value v hp x < value v hp (x - c • y) := by
  obtain ⟨n,a,ha,rfl⟩ := presentation hp hx
  obtain ⟨m,b,hb,rfl⟩ := presentation hp hy
  rw [value_term v hp ha, value_term v hp hb] at h
  obtain ⟨rfl,hab⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨c,hc⟩ := v.cancel ha hb hab
  refine ⟨c,?_⟩
  have he : term F p n a - c • term F p n b = term F p n (a - c • b) := by
    unfold term
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K R F,
      map_sub, map_mul, sub_mul, mul_assoc]
  have hr : residue R (a - c • b) = residue R a - c • residue R b := by
    rw [map_sub, Algebra.smul_def, Algebra.smul_def, map_mul, res_scal]
  rw [he, value_term v hp ha]
  -- `v.ord 0` is unconstrained: check the residue before using the strict branch.
  by_cases hz : residue R (a - c • b) = 0
  · exact value_jump v hp n _ hz
  · have hlt := hc.resolve_left (fun hzero ↦ hz (hr.trans hzero))
    right
    rw [value_term v hp hz, hr, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl,hlt⟩

end DVR

/-- Prepend the order of a chosen uniformizer to the flag on the residue field.
No compatibility of the order on `G` with translations is required. -/
def dvr (v : FlagOrder K (ResidueField R) G) (F : Type) [Field F] [Algebra R F]
    [IsFractionRing R F] [Algebra K F] [IsScalarTower K R F] (hp : Irreducible p) :
    FlagOrder K F (ℤ ×ₗ G) where
  ord := DVR.value v hp
  mul := DVR.value_mul v hp
  scal := DVR.value_scal v hp
  add := DVR.value_add v hp
  cancel := DVR.value_cancel v hp

variable [Algebra K F] [IsScalarTower K R F]
  (v : FlagOrder K (ResidueField R) G) (hp : Irreducible p)

/-- The formula for a normalized term, including poles. -/
theorem dvr_ord_mul_zpow (n : ℤ) {a : R} (ha : IsUnit a) :
    (v.dvr F hp).ord (algebraMap R F a * algebraMap R F p ^ n) =
      toLex (n, v.ord (residue R a)) :=
  DVR.value_term v hp ((residue_ne_zero_iff_isUnit _).2 ha)

/-- The chosen uniformizer has order `(1,0)`. -/
theorem dvr_ord_uniformizer :
    (v.dvr F hp).ord (algebraMap R F p) = toLex (1, 0) := by
  simpa only [map_one, one_mul, zpow_one, v.one] using
    v.dvr_ord_mul_zpow (F := F) hp 1 (isUnit_one (M := R))

/-- The first coordinate vanishes on units and the second sees their residue. -/
theorem dvr_ord_of_isUnit {a : R} (ha : IsUnit a) :
    (v.dvr F hp).ord (algebraMap R F a) = toLex (0, v.ord (residue R a)) := by
  simpa only [zpow_zero, mul_one] using v.dvr_ord_mul_zpow (F := F) hp 0 ha

theorem dvr_ord_unit (u : Rˣ) :
    (v.dvr F hp).ord (algebraMap R F (u : R)) = toLex (0, v.ord (residue R u)) :=
  v.dvr_ord_of_isUnit hp u.isUnit

end Positive.Active.Deng.Growth55.FlagOrder

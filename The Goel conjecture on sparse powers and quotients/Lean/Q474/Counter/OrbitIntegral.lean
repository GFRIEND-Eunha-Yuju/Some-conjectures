import Q474.Counter.IndexWeight

/-! For the Laurent coordinates one fixed non-unit test per generator
is enough. Each regular function uses only finitely many generators. -/

open AlgebraicGeometry Filter OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {k K R ι : Type} [Field k] [Field K] [NumberField K] [CommRing R] [Algebra k R]

theorem adjoin_integral (base : k →+* K) (x : ι → R)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (test : FinPlace K → (Sp R).pt K → Prop)
    (hb : ∀ v z, test v z → z.toRingHom.comp (algebraMap k R) = base)
    (hg : ∀ i, ∀ᶠ v in cofinite, ∀ z, test v z → v.valuation K (z.toRingHom (x i)) ≤ 1)
    (a : R) :
    ∀ᶠ v in cofinite, ∀ z, test v z → v.valuation K (z.toRingHom a) ≤ 1 := by
  have ha : a ∈ Algebra.adjoin k (Set.range x) := by rw [hx]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem b h =>
    obtain ⟨i,rfl⟩ := h
    exact hg i
  | algebraMap b =>
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one (base b))]
      with v hv z hz
    rw [← RingHom.comp_apply, hb v z hz]
    exact (v.abv_le_one_iff _).mp hv
  | add a b _ _ ha hb' =>
    filter_upwards [ha,hb'] with v hva hvb z hz
    rw [map_add]
    exact (v.valuation K).map_add_le (hva z hz) (hvb z hz)
  | mul a b _ _ ha hb' =>
    filter_upwards [ha,hb'] with v hva hvb z hz
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right zero_le (hvb z hz)).trans (hva z hz)

theorem orbit_integral (base : k →+* K) (x : ι → R)
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (g : ι → K) (hg : ∀ i, g i ≠ 0) (d : ι → ℤ)
    (test : FinPlace K → (Sp R).pt K → Prop)
    (hb : ∀ v z, test v z → z.toRingHom.comp (algebraMap k R) = base)
    (he : ∀ v z, test v z → ∃ m : ℕ, v.valuation K (m : K) = 1 ∧
      ∀ i, z.toRingHom (x i) = (m : K) ^ d i * (g i) ^ m) (a : R) :
    ∀ᶠ v in cofinite, ∀ z, test v z → v.valuation K (z.toRingHom a) ≤ 1 := by
  apply adjoin_integral base x hx test hb _ a
  intro i
  have hh : ∀ᶠ v : FinPlace K in cofinite, v.valuation K (g i) = 1 :=
    eventually_cofinite.mpr (finite_nonunits (hg i))
  filter_upwards [hh] with v hv z hz
  obtain ⟨m,hm,h⟩ := he v z hz
  rw [h i, map_mul, map_pow, map_zpow₀, hm, hv, one_pow, one_zpow, one_mul]

end Q474.Counter

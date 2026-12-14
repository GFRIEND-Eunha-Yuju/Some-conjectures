import Q474.Geometry.PrimeDecision
import Q474.Geometry.EffectiveGeometry
import Q474.Geometry.PrimeOrbitGraph

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

variable {K : Type} [Field K] {X : SchFT K}

def primeChart (c : AGChart X) : Prop := c.P.eqns.ideal.IsPrime

theorem primeChart.integral {c : AGChart X} (h : primeChart c) :
    AlgebraicGeometry.IsIntegral c.P.obj.X := by
  have : c.P.eqns.ideal.IsPrime := h
  exact (affine_isIntegral_iff (CommRingCat.of c.P.eqns.Ring)).mpr inferInstance

theorem primeChart.nonempty {c : AGChart X} (h : primeChart c) :
    (c.U : Set X.X).Nonempty := by
  have := h.integral
  exact Set.range_nonempty c.f.hom

theorem primeChart.of_mem [AlgebraicGeometry.IsIntegral X.X] {c : AGChart X}
    {x : X.X} (hx : x ∈ c.U) : primeChart c := by
  obtain ⟨z,_⟩ := hx
  have : Nonempty c.P.obj.X := ⟨z⟩
  have hd : IsDomain c.P.eqns.Ring :=
    (affine_isIntegral_iff (CommRingCat.of c.P.eqns.Ring)).mp
      (isIntegral_of_isOpenImmersion (X := c.P.obj.X) (Y := X.X) c.f.hom)
  let q := Ideal.Quotient.mk c.P.eqns.ideal
  refine ⟨fun ht => ?_, ?_⟩
  · have h : q 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [ht]; trivial)
    exact one_ne_zero ((map_one q).symm.trans h)
  · intro u v huv
    have h : q (u * v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr huv
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).imp Ideal.Quotient.eq_zero_iff_mem.mp
      Ideal.Quotient.eq_zero_iff_mem.mp

def integralAtlas (u : AGAtlas X) (c : AGChart X) : Prop :=
  primeChart c ∧ ∀ i, (u.chart i).U = ⊥ ∨
    (primeChart (u.chart i) ∧ ∃ d : AGChart X, primeChart d ∧ d.U ≤ c.U ⊓ (u.chart i).U)

theorem integralAtlas_iff (X : SchFT K) :
    (∃ (u : AGAtlas X) (c : AGChart X), integralAtlas u c) ↔
      AlgebraicGeometry.IsIntegral X.X := by
  classical
  constructor
  · rintro ⟨u,c,hc,h⟩
    have : AlgebraicGeometry.IsReduced X.X := by
      have (x : X.X) : _root_.IsReduced (X.X.presheaf.stalk x) := by
        obtain ⟨i,hi⟩ := u.cover x
        rcases h i with he | ⟨hp,_⟩
        · rw [he] at hi
          exact False.elim hi
        have := hp.integral
        obtain ⟨v,rfl⟩ := hi
        exact isReduced_of_injective _
          (asIso <| (u.chart i).f.hom.stalkMap v).commRingCatIsoToRingEquiv.injective
      exact isReduced_of_isReduced_stalk _
    have := hc.integral
    have : IsDominant c.f.hom := by
      constructor
      change Dense (Set.range c.f.hom)
      apply dense_iff_inter_open.mpr
      rintro U ho ⟨x,hx⟩
      obtain ⟨i,hi⟩ := u.cover x
      rcases h i with he | ⟨hp,d,hd,hle⟩
      · rw [he] at hi
        exact False.elim hi
      have := hp.integral
      obtain ⟨v,hv⟩ := hi
      obtain ⟨y,hy⟩ := hd.nonempty
      obtain ⟨w,hw⟩ := (hle hy).2
      obtain ⟨z,hz⟩ := nonempty_preirreducible_inter
        (ho.preimage (u.chart i).f.hom.continuous)
        (c.U.isOpen.preimage (u.chart i).f.hom.continuous)
        ⟨v,by change (u.chart i).f.hom v ∈ U; rwa [hv]⟩
        ⟨w,by change (u.chart i).f.hom w ∈ c.U; rw [hw]; exact (hle hy).1⟩
      exact ⟨(u.chart i).f.hom z,hz⟩
    have := irreducibleSpace_of_isDominant c.f.hom
    exact isIntegral_of_irreducibleSpace_of_isReduced X.X
  · intro h
    obtain ⟨u⟩ : Nonempty (AGAtlas X) := inferInstance
    obtain ⟨x⟩ : Nonempty X.X := inferInstance
    obtain ⟨j,hj⟩ := u.cover x
    refine ⟨u,u.chart j,primeChart.of_mem hj,fun i => ?_⟩
    by_cases he : (u.chart i).U = ⊥
    · exact Or.inl he
    have hn : ((u.chart i).U : Set X.X).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun h => he (SetLike.coe_injective h))
    obtain ⟨z,hz⟩ := nonempty_preirreducible_inter
      (u.chart j).U.isOpen (u.chart i).U.isOpen ⟨x,hj⟩ hn
    obtain ⟨d,hd,hle⟩ := AGChart.exists_small (X := X)
      (U := (u.chart j).U ⊓ (u.chart i).U) (x := z) hz
    exact Or.inr ⟨primeChart.of_mem hz.2,d,primeChart.of_mem hd,hle⟩

set_option maxHeartbeats 2400000 in
theorem semi_integral_atlas :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : _root_.IsIntegral ℤ a) (_ : Rational.Relation a rel),
      ESCH K X, semi (AlgebraicGeometry.IsIntegral X.X)) := by
  eff_intro' K a rel hgen ha hr X
  eff_have : INPUT c : AGChart X, semi (primeChart c)
  · eff_intro c
    unfold primeChart
    eff_apply can_semi_of_decide
    eff_apply effective_mv_ideal_prime (Fin c.P.n) K a rel c.P.eqns.ideal hgen ha hr <;> eff
  eff_have : INPUT c : AGChart X, getE c.U
  · eff_intro c
    unfold AGChart.U
    eff
  eff_semi_via ∃ (u : AGAtlas X) (c : AGChart X), integralAtlas u c
  · unfold integralAtlas
    eff
  · exact integralAtlas_iff X

end
end Q474.Geometry



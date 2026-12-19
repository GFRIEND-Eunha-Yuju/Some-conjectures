import TestFraction60Clear

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {V W X : ComplexVariety} {K M D C B L Bt Lt Bc Lc : WeilDivisor V.scheme}
    {u t c : ℚ} {m : ℕ} {P : RationalWeilDivisor V.scheme}
    {Q : RationalWeilDivisor X.scheme}

/-- The two systems do not use separately chosen denominators or canonical divisors. -/
structure Both (V : ComplexVariety) (K M D C : WeilDivisor V.scheme)
    (P : RationalWeilDivisor V.scheme) (t c : ℚ) (m : ℕ)
    (Bt Lt Bc Lc : WeilDivisor V.scheme) : Prop where
  left : Cleared V K M D P t m Bt Lt
  right : Cleared V K M C P c m Bc Lc
  lt : t < c
  den_t : t.den ∣ m
  den_c : c.den ∣ m

theorem Both.difference (h : Both V K M D C P t c m Bt Lt Bc Lc) :
    ∃ q : ℕ, 0 < q ∧ (q : ℚ) = (m : ℚ) * (c - t) ∧ Lt - Lc = q • M ∧
      m • (D - C) = (Bt - Bc) + q • M := by
  have hq0 : 0 < (m : ℚ) * (c - t) := mul_pos (by exact_mod_cast h.left.pos) (sub_pos.mpr h.lt)
  let z := (m / c.den : ℕ) * (c.num : ℤ) - (m / t.den : ℕ) * (t.num : ℤ)
  have hz : (z : ℚ) = (m : ℚ) * (c - t) := by
    dsimp only [z]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [← Rat.den_mul_eq_num,← Rat.den_mul_eq_num,← mul_assoc,← mul_assoc,
      ← Nat.cast_mul,← Nat.cast_mul,Nat.div_mul_cancel h.den_c,Nat.div_mul_cancel h.den_t,mul_sub]
  have hz0 : 0 < z := by exact_mod_cast (hz.trans_gt hq0)
  have hq : (z.toNat : ℚ) = (m : ℚ) * (c - t) := by
    rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz0.le
  have eq : Lt - Lc = z.toNat • M := by
    ext E
    have et : (Lt E : ℚ) = (m : ℚ) * (-P E - t * (M E : ℚ)) := DFunLike.congr_fun h.left.mult E
    have ec : (Lc E : ℚ) = (m : ℚ) * (-P E - c * (M E : ℚ)) := DFunLike.congr_fun h.right.mult E
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq,et,ec]
    ring
  refine ⟨z.toNat,by omega,hq,eq,?_⟩
  rw [show D - C = (D - K) - (C - K) by abel,smul_sub,h.left.integral,h.right.integral,← eq]
  abel

/-- Exact pullback of the entire decomposition with the *same* base Cartier
data. This is not a second independent choice of a semiample multiple. -/
theorem Cleared.cover (hX : X.IsNormal) (f : V.scheme ⟶ X.scheme) [IsDominant f]
    (hQ : IsQCartier X.scheme Q) (h : Cleared V K M D (pullbackQCartier hX f Q hQ) u m B L)
    (hn : V.IsNormal) (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Cleared W (lift p K) (lift p M) (lift p D) (pullbackQCartier hX (p ≫ f) Q hQ) u m
      (lift p B) (lift p L) := by
  have := dominant p
  refine ⟨h.pos,?_,?_,h.free.cover hn W hw p,?_⟩
  · rw [rounded_etale hn hw p hX f Q hQ K M u,h.wall]
  · ext F
    change (L (down p F) : ℚ) = (m : ℚ) *
      (-pullbackQCartier hX (p ≫ f) Q hQ F - u * (M (down p F) : ℚ))
    rw [qcoeff_etale hn hw p hX f Q hQ F]
    exact DFunLike.congr_fun h.mult (down p F)
  · ext F
    simp only [Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.add_apply,lift_apply]
    exact DFunLike.congr_fun h.integral (down p F)

theorem Cleared.cover_bc (h : Cleared V K M D P u m B L)
    (hn : V.IsNormal) (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    (pullDiv V W hn hw p L).IsBC := pullDiv_bc V W hn hw p L h.free.equations

theorem Both.cover (hX : X.IsNormal) (f : V.scheme ⟶ X.scheme) [IsDominant f]
    (hQ : IsQCartier X.scheme Q) (h : Both V K M D C (pullbackQCartier hX f Q hQ) t c m Bt Lt Bc Lc)
    (hn : V.IsNormal) (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    Both W (lift p K) (lift p M) (lift p D) (lift p C) (pullbackQCartier hX (p ≫ f) Q hQ)
      t c m (lift p Bt) (lift p Lt) (lift p Bc) (lift p Lc) :=
  ⟨h.left.cover hX f hQ hn hw p,h.right.cover hX f hQ hn hw p,h.lt,h.den_t,h.den_c⟩

/-- Exact nonnegative rational boundary on an SNC support: off this family
the *integer* branch multiplicities also vanish. -/
theorem Both.off (h : Both V K M D C P t c m Bt Lt Bc Lc) (E : PrimeDivisor V.scheme)
    (ho : (rationalize V.scheme K - P) E = 0 ∧ M E = 0) :
    delta (rationalize V.scheme K - P) M t E = 0 ∧ Bt E = 0 ∧
    delta (rationalize V.scheme K - P) M c E = 0 ∧ Bc E = 0 :=
  ⟨(h.left.off E ho).1,(h.left.off E ho).2,h.right.off E ho⟩

/-- The same SNC labels after base change, without imposing irreducibility
of their inverse images. -/
theorem cover_support (hX : X.IsNormal) (f : V.scheme ⟶ X.scheme) [IsDominant f]
    (hQ : IsQCartier X.scheme Q) {n : ℕ} {T : Fin n → V.scheme.IdealSheafData}
    (snc : V.structural.SNC T)
    (off : ∀ E : PrimeDivisor V.scheme, (∀ k, E.1 ∉ (T k).support) →
      (rationalize V.scheme K - pullbackQCartier hX f Q hQ) E = 0 ∧ M E = 0)
    (hn : V.IsNormal) (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p]
    (hs : W.structural = p ≫ V.structural) :
    letI := dominant p
    W.structural.SNC (fun k ↦ (T k).comap p) ∧
    ∀ F : PrimeDivisor W.scheme, (∀ k, F.1 ∉ ((T k).comap p).support) →
      (rationalize W.scheme (lift p K) - pullbackQCartier hX (p ≫ f) Q hQ) F = 0 ∧ lift p M F = 0 := by
  have := dominant p
  refine ⟨by rw [hs]; exact snc.precomp p,fun F hF ↦ ?_⟩
  have hi (k) : (down p F).1 ∉ (T k).support := by
    have hh := hF k
    rw [Scheme.IdealSheafData.support_comap] at hh
    exact hh
  rw [Finsupp.sub_apply,qcoeff_etale hn hw p hX f Q hQ F]
  exact off (down p F) hi

/-- Denominator shared by both wall parameters, valid for singular Q-Cartier bases. -/
def common (hQ : IsQCartier X.scheme Q) (t c : ℚ) : ℕ := hQ.data.index * (t.den * c.den)

theorem clear_both [IsAffine X.scheme] (hX : X.IsNormal) (f : V.scheme ⟶ X.scheme) [IsDominant f]
    (hQ : IsQCartier X.scheme Q) (hn : V.IsNormal) (K : WeilDivisor V.scheme)
    (hf : FreeDiv V (-M)) (ht : 0 < t) (htc : t < c) :
    let P := pullbackQCartier hX f Q hQ
    let A := rationalize V.scheme K - P
    ∃ Bt Lt Bc Lc, Both V K M (rounded A M t) (rounded A M c) P t c (common hQ t c) Bt Lt Bc Lc := by
  let k := common hQ t c
  have hp : 0 < k := Nat.mul_pos hQ.data.index_pos (Nat.mul_pos t.den_pos c.den_pos)
  have hi : hQ.data.index ∣ k := dvd_mul_right _ _
  have hd : t.den * c.den ∣ k := dvd_mul_left _ _
  have dt : t.den ∣ k := dvd_trans (dvd_mul_right _ _) hd
  have dc : c.den ∣ k := dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨T,L,hl⟩ := clear_at hX f hQ hn K hf ht.le hp hi dt
  obtain ⟨U,N,hr⟩ := clear_at hX f hQ hn K hf (ht.trans htc).le hp hi dc
  exact ⟨T,L,U,N,hl,hr,htc,dt,dc⟩

#print axioms Both.difference
#print axioms Both.cover
#print axioms Cleared.cover_bc
#print axioms Both.off
#print axioms cover_support
#print axioms clear_both
end Q478.Fraction60

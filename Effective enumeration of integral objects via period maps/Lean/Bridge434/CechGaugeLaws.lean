import CechGauge

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U}

theorem gauge_refl (c : Twist K D x) : c.Gauge c := by
  refine ⟨x ≫ D.unit, by simp, by simp, ?_⟩
  intro σ
  refine Eq.trans ?_ ((GroupoidLaws.left (D := D) (c.arrow σ)).trans
    ((GroupoidLaws.right (D := D) (c.arrow σ)).symm.trans ?_))
  · refine Datum.join_congr (D := D) ?_ rfl
    rw [← Category.assoc, ← Category.assoc, c.source]
  · refine Datum.join_congr (D := D) rfl ?_
    rw [← Category.assoc, c.target]

theorem Gauge.trans {c d e : Twist K D x} (h : c.Gauge d) (k : d.Gauge e) :
    c.Gauge e := by
  obtain ⟨r, rs, rt, hr⟩ := h
  obtain ⟨q, qs, qt, hq⟩ := k
  refine ⟨D.join r q (rt.trans qs.symm), by rw [Atlas.join_s, rs],
    by rw [Atlas.join_t, qt], ?_⟩
  intro σ
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D) (c.arrow σ) r q
    (by rw [c.target, rs]) (rt.trans qs.symm)))
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D)
    (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r) (d.arrow σ) q
    (by rw [Category.assoc, rt, d.source]) (by rw [d.target, qs])).symm.trans ?_)
  · refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D)
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r)
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ q) (e.arrow σ)
      (by rw [Category.assoc, Category.assoc, rt, qs])
      (by rw [Category.assoc, qt, e.source])).trans ?_)
    · exact Datum.join_congr (D := D) (D.pre_join _ r q (rt.trans qs.symm)) rfl
    · exact Datum.join_congr (D := D) rfl (hq σ)
  · exact Datum.join_congr (D := D) (hr σ) rfl

#print axioms gauge_refl
#print axioms Gauge.trans
end
end Bridge434.Cech.Twist

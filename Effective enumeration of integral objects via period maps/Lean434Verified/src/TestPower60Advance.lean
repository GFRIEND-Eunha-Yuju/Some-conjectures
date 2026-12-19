import TestPower60Route

noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {W : ComplexVariety} {hw : W.IsNormal} {Q : WeilDivisor W.scheme} {q : ℤ}
    {b : (divMod W hw Q).H q} {F : PrimeDivisor W.scheme}

variable {S : Finset (PrimeDivisor W.scheme)} {s : Set ↥S} {R : WeilDivisor W.scheme}

private lemma nzPreimage {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {a : B} (ha : a ≠ 0) : ∃ z, z ≠ 0 ∧ e z = a := by
  obtain ⟨z,rfl⟩ := e.surjective a
  exact ⟨z,fun eq ↦ ha (by rw [eq, map_zero]),rfl⟩

private theorem advance_at {Y Z : Scheme.{0}} (i : Y ⟶ W.scheme) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal (centres S) s) (a : (i.map𝒪.pullMod (divMod W hw R)).H q)
    (ha : a ≠ 0) (r : Route b F i R a)
    (snc : W.structural.SNC (centres S)) (G : ↥S) (hg : G ∉ s)
    (j : Z ⟶ Y) [IsClosedImmersion j] (hj : j.ker = (centres S G).comap i) :
    Reached b F (multiIdeal (centres S) s) (R - Finsupp.single G.val 1) ∨
      Reached b F (multiIdeal (centres S) (insert G s)) R := by
  have := snc.smooth
  have hu := prime_labelMap W hw R G.val
  rcases (snc_stratum_step snc s i hi G hg hu j hj q a ha).2 with ⟨z,hz,eq⟩ | hn
  · exact Or.inl ⟨Y,i,inferInstance,hi,z,hz,r.lower G.val hz eq⟩
  · obtain ⟨z,hz,eq⟩ := nzPreimage (flagEquiv i j (divMod W hw R) q) hn
    exact Or.inr ⟨Z,j ≫ i,inferInstance,ker_insert_label s i hi G j hj,z,hz,
      r.cut G.val j hj hz eq⟩

theorem Reached.step (h : Reached b F (multiIdeal (centres S) s) R)
    (snc : W.structural.SNC (centres S)) (G : ↥S) (hg : G ∉ s) :
    Reached b F (multiIdeal (centres S) s) (R - Finsupp.single G.val 1) ∨
      Reached b F (multiIdeal (centres S) (insert G s)) R := by
  obtain ⟨Y,i,ci,hi,a,ha,r⟩ := h
  exact advance_at i hi a ha r snc G hg ((centres S G).comap i).subschemeι (ker_subschemeι _)

#print axioms Reached.step
end Q478.Power60

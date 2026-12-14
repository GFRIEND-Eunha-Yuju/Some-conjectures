import Q473.HeightBridge.HyperplaneGlue

/-!
# Choosing one twist section nonzero at all associated points

On each chart the bad sections for an associated prime form a linear
subspace of the space of compatible sections. The prime and the section
avoiding it may initially vary independently from chart to chart.
-/

namespace Q473.Height.LineAtlas

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k F A : Type} [Field k] [Field F] [Algebra k F]

private theorem simultaneous_avoidance [Infinite k] {V ι : Type}
    [AddCommGroup V] [Module k V] [Finite ι] (S : ι → Submodule k V)
    (proper : ∀ i, ∃ x, x ∉ S i) : ∃ x, ∀ i, x ∉ S i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ x, ∀ i ∈ s, x ∉ S i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := proper i
      let bad (j : ι) := {r : k | x + r • y ∈ S j}
      have sparse (j : ι) (hj : j ∈ insert i s) : (bad j).Subsingleton := by
        intro r hr t ht
        change x + r • y ∈ S j at hr
        change x + t • y ∈ S j at ht
        by_contra hrt
        have hdiff : (r - t) • y ∈ S j := by
          simpa only [sub_smul, add_sub_add_left_eq_sub] using (S j).sub_mem hr ht
        have hys := (S j).smul_mem (r - t)⁻¹ hdiff
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrt), one_smul] at hys
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hy hys
        · have hxs := (S j).sub_mem hr ((S j).smul_mem r hys)
          exact hx j hj (by simpa only [add_sub_cancel_right] using hxs)
      have hfinite : (⋃ j ∈ insert i s, bad j).Finite :=
        (Finset.finite_toSet (insert i s)).biUnion fun j hj => (sparse j hj).finite
      obtain ⟨r, hr⟩ := hfinite.exists_notMem
      refine ⟨x + r • y, ?_⟩
      intro j hj hmem
      exact hr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hmem⟩⟩)
  obtain ⟨x, hx⟩ := aux Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

private theorem regular_of_avoids {R : Type} [CommRing R] [IsNoetherianRing R]
    {u : R} (avoid : ∀ P ∈ associatedPrimes R R, u ∉ P) :
    Function.Injective (fun x : R => u * x) := by
  intro x y h
  by_contra hne
  have hz : u ∈ ⋃ P ∈ associatedPrimes R R, (P : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors R R]
    refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
    change u * (x - y) = 0
    rw [mul_sub, sub_eq_zero]
    exact h
  obtain ⟨P, hp⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hP, hu⟩ := Set.mem_iUnion.mp hp
  exact avoid P hP hu

private theorem finite_associated (R : Type) [CommRing R] [IsNoetherianRing R] :
    Finite ↥(associatedPrimes R R) :=
  Set.finite_coe_iff.mpr (associatedPrimes.finite R R)

variable (L : LineAtlas k F A) (σ : ↥L.Hyper)

/-- Sections of the twisting bundle on the hyperplane. -/
def multiplierSections (q : ℕ) : Submodule k (∀ a, L.hyperplaneRing σ a) where
  carrier := {u | L.TwistCompatible σ q u}
  zero_mem' := by
    intro a b
    simp only [Pi.zero_apply, map_zero, zero_mul]
  add_mem' := by
    intro u v hu hv a b
    simp only [Pi.add_apply, map_add, add_mul, hu a b, hv a b]
  smul_mem' := by
    intro c u hu a b
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, hu a b]

def vanishesAtPrime (q : ℕ) (a : A) (P : Ideal (L.hyperplaneRing σ a)) :
    Submodule k ↥(L.multiplierSections σ q) where
  carrier := {u | u.val a ∈ P}
  zero_mem' := P.zero_mem
  add_mem' := by
    intro u v hu hv
    exact P.add_mem hu hv
  smul_mem' := by
    intro c u hu
    change c • u.val a ∈ P
    exact P.smul_of_tower_mem c hu

/-- Nonvanishing at one specified associated point is all that is
required of any one section in the input family. -/
def GeneratedAtAssociated (q : ℕ) : Prop :=
  ∀ a, ∀ P ∈ associatedPrimes (L.hyperplaneRing σ a) (L.hyperplaneRing σ a),
    ∃ u : ∀ b, L.hyperplaneRing σ b, L.TwistCompatible σ q u ∧ u a ∉ P

theorem regular_multiplier_of_generation [Infinite k] [Finite A]
    [∀ a, IsNoetherianRing (L.hyperplaneRing σ a)] (q : ℕ)
    (gen : L.GeneratedAtAssociated σ q) :
    ∃ u : ∀ a, L.hyperplaneRing σ a, L.TwistCompatible σ q u ∧
      ∀ a, Function.Injective (fun z : L.hyperplaneRing σ a => u a * z) := by
  let primes := fun a => associatedPrimes (L.hyperplaneRing σ a) (L.hyperplaneRing σ a)
  let _ : ∀ a, Finite ↥(primes a) :=
    fun a => finite_associated (L.hyperplaneRing σ a)
  let bad := fun i : Σ a, ↥(primes a) => L.vanishesAtPrime σ q i.1 i.2.val
  have proper (i : Σ a, ↥(primes a)) : ∃ u, u ∉ bad i := by
    obtain ⟨u, hu, hP⟩ := gen i.1 i.2.val i.2.property
    refine ⟨⟨u, hu⟩, ?_⟩
    change u i.1 ∉ i.2.val
    exact hP
  obtain ⟨u, hu⟩ := simultaneous_avoidance (k := k) (V := ↥(L.multiplierSections σ q))
    (ι := Σ a, ↥(primes a)) bad proper
  exact ⟨u.val, u.property, fun a => regular_of_avoids fun P hP => hu ⟨a, P, hP⟩⟩

def HyperplaneGeneration (n : ℕ) : Prop :=
  (∀ a, IsNoetherianRing (L.hyperplaneRing σ a)) ∧
  (∃ q : ℕ, 0 < q ∧ L.GeneratedAtAssociated σ q) ∧
  (∀ d, FiniteDimensional k ↥(L.hyperplaneSections σ d)) ∧
  ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
    (Module.finrank k ↥(L.hyperplaneSections σ d) : ℝ) ≤ P.eval (d : ℝ)

theorem hyperplaneTwist_of_generation [Infinite k] [Finite A] (n : ℕ)
    (h : L.HyperplaneGeneration σ n) : Nonempty (L.HyperplaneTwist σ n) := by
  obtain ⟨hnoeth, ⟨q, hq, gen⟩, hfinite, hpoly⟩ := h
  let _ : ∀ a, IsNoetherianRing (L.hyperplaneRing σ a) := hnoeth
  exact L.hyperplaneTwist_of_hilbert σ n
    ⟨⟨q, hq, L.regular_multiplier_of_generation σ q gen⟩, hfinite, hpoly⟩

end

end Q473.Height.LineAtlas

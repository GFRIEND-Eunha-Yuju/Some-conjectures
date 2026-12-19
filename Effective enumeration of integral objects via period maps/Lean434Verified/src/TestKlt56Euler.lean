import TestKltGeometry44Cohom

/-! # An intrinsic integer attached to the reduced fibre

The equivariant projective embedding may depend on the prime and the
operator. Its Euler number does not. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.QC OAI.NumberTheory.Transcendence.ModSh
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Positive.PathGeneration Positive.PathGeneration.AtlasReduction Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1700000
namespace Positive.TheoremSix.Klt56
open KltDescent
open private dim_closed constants_rank from TestKltGeometry44Cohom
open private structure_fp from TestKltGeometry44Restriction
open private fibre_dvd from TestKltGeometry44SNC
variable {Y B T : Scheme.{0}}

/-- Used on proper fibres; `euler_closed` proves the cutoff in projective space. -/
def euler (f : Y ⟶ Sp ℂ) : ℤ :=
  letI := Y.𝒪.self.scalar f.spSections
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (finrank ℂ (Y.𝒪.self.H i) : ℤ)

private theorem euler_closed {J : Type} [Finite J] (j : Y ⟶ Plane.space ℂ J)
    [IsClosedImmersion j] (f : Y ⟶ Sp ℂ) (w : j ≫ prod.fst = f) :
    (euler f : ℚ) = Euler.chi (j.map𝒪.pushMod Y.𝒪.self) := by
  have := Plane.locally_noetherian ℂ J
  let := Y.𝒪.self.scalar f.spSections
  unfold euler
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (Nat.card J + 1)),Int.cast_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dim_closed j f w]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  intro i hi
  by_contra hn
  have bound : (Nat.card J : ℤ) ≤ (i : ℤ) := by
    have : ¬ i < Nat.card J + 1 := by simpa using hn
    omega
  have : Subsingleton ((j.map𝒪.pushMod Y.𝒪.self).H i) :=
    (Plane.good_qc ((structure_fp Y).pushMod j).qc).vanish i bound
  have bij := (j.map𝒪.isPush_counitMod Y.𝒪.self).bijective_H_closed
    (IsClosedImmersion.isClosedEmbedding j) i
  have : Subsingleton (Y.𝒪.self.H i) := bij.surjective.subsingleton
  exact hi (by simp [Module.finrank_zero_of_subsingleton])

/-- Higher coherent vanishing is sufficient but not necessary for the
numerical test: odd and even positive ranks may instead cancel. -/
theorem euler_one (f : Y ⟶ Sp ℂ)
    (hf : Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    (van : ∀ i : ℕ, 0 < i → Subsingleton (Y.𝒪.self.H i)) : euler f = 1 := by
  let := Y.𝒪.self.scalar f.spSections
  unfold euler
  rw [finsum_eq_single _ 0]
  · simp [constants_rank f hf]
  intro i hi
  have := van i (Nat.pos_of_ne_zero hi)
  simp [Module.finrank_zero_of_subsingleton]

/-- Use the original scheme morphism `v`. The operator need not preserve v
on all of B, only the indicated set of complex points on one fibre. -/
theorem prime_dvd_euler (v : B ⟶ T) [IsProjective v] (t : T.pt ℂ)
    (b : B.pt ℂ) (hb : v.pt b = t) (D : End B) (l : ℕ) (hl : l.Prime)
    (pow : D ^ l = 1) (free : ∀ y : B.pt ℂ, D.pt y ≠ y)
    (pres : ∀ y : B.pt ℂ, v.pt y = t → v.pt (D.pt y) = t)
    [Nonempty ↥(red (pullback v t.hom))] :
    (l : ℤ) ∣ euler (ι (pullback v t.hom) ≫ pullback.snd v t.hom) := by
  obtain ⟨J,_,k,w,cl,rep,_,N,_,_,tail⟩ := fibre_dvd v t b hb D l hl pow free pres
  have := IsProjective.isProper v
  let F := pullback v t.hom
  let f := ι F ≫ pullback.snd v t.hom
  let j := ι F ≫ prod.lift (pullback.snd v t.hom) (pullback.fst v t.hom ≫ k)
  obtain ⟨cj,z,hz⟩ := Euler.fibre_chi v t k w rep l
    (eventually_atTop.2 ⟨N,fun n hn ↦ (tail n hn).2⟩)
  refine ⟨z,?_⟩
  apply (show Function.Injective (Int.cast : ℤ → ℚ) from Int.cast_injective)
  rw [Int.cast_mul,Int.cast_natCast]
  exact (euler_closed j f (by simp [j,f])).trans hz

#print axioms euler_one
#print axioms prime_dvd_euler
end Positive.TheoremSix.Klt56

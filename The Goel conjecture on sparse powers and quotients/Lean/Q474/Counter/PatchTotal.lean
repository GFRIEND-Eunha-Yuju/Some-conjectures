import Q474.Counter.PatchContact
import Q474.Counter.TotalContact
import Q474.Counter.BoundaryPrimes

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical

namespace Q474.Counter
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {A D : Set X} {n r : ℕ}

theorem patch_unit_outside {P B : ℕ} (hP : 0 < P) (hd : B ∣ P)
    {T : Finset (FinPlace L)} (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (v : FinPlace L) (hv : v ∉ T) : v.valuation L (B : L) = 1 := by
  apply guard_of_dvd v hd
  by_contra hn
  exact hv (hT v (((mem_indexPlaces_iff_dvd ∅ P hP v).mp
    ((mem_indexPlaces ∅ P hP v).mpr ⟨hn,by simp⟩)).1))

set_option maxHeartbeats 800000 in
theorem total_of_patches (first : Homogeneous π A) (second : Homogeneous π D)
    {ps : Fin first.embedding.n → List (MvPolynomial (Fin n ⊕ Fin first.embedding.n) K)}
    {qs : Fin second.embedding.n → List (MvPolynomial (Fin n ⊕ Fin second.embedding.n) K)}
    {f g : MvPolynomial (Fin n) K} {B C P : ℕ}
    (hb : PatchBound B ps first.equations f) (hc : PatchBound C qs second.equations g)
    (hP : 0 < P) (hB : B ∣ P) (hC : C ∣ P)
    (T : Finset (FinPlace L)) (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (l m : ℕ) (hm : 0 < m) (z : Fin r → L) (hz : ∀ i, z i ≠ 0)
    (x : X.pt L) (e : K →+* L) (hx : (π.pt x).toRingHom = e) (t : Fin n → L)
    (ht : ∀ v : FinPlace L, v ∉ T → v.valuation L (m : L) = 1 →
      ∀ i, v.valuation L (t i) ≤ 1)
    (hf : f.eval₂ e t = 1) (hg : g.eval₂ e t = ∏ i, z i)
    (hp : ∀ j w, first.embedding.Rep x w → w j = 1 →
      ∀ p ∈ ps j, p.eval₂ e (Sum.elim t w) = 0)
    (hq : ∀ j w, second.embedding.Rep x w → w j = 1 →
      ∀ q ∈ qs j, q.eval₂ e (Sum.elim t w) = 0)
    {height correction cost : ℝ}
    (h : height ≤ (l : ℝ) * Contact.count (π := π) (D := A) (Sum.inr first) x +
      Contact.count (π := π) (D := D) (Sum.inr second) x + ((l : ℝ) + 1) * correction + cost) :
    height ≤ radical (radicalPlaces T m z hz) z +
      (((l : ℝ) + 1) * (Real.log m + (∑ v ∈ T, primeWeight v) + correction) + cost) := by
  refine total_of_reductions (Sum.inr first) (Sum.inr second) x l T m hm z hz ?_ ?_ h
  · intro v hv hu hit
    have hlt := contact_of_patchBound first hb v (patch_unit_outside hP hB hT v hv)
      e t (ht v hv hu) x hx hp hit
    rw [hf,map_one] at hlt
    exact lt_irrefl _ hlt
  · intro v hv hu hit
    rw [← hg]
    exact contact_of_patchBound second hc v (patch_unit_outside hP hC hT v hv)
      e t (ht v hv hu) x hx hq hit

end Q474.Counter


import Q474.Counter.PatchTotal
import Q474.Counter.PatchOrbit

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical

namespace Q474.Counter
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {A : Set X} {n : ℕ}

theorem boundary_of_patches (first : Homogeneous π A)
    {ps : Fin first.embedding.n → List (MvPolynomial (Fin n ⊕ Fin first.embedding.n) K)}
    {B P : ℕ} (hb : PatchBound B ps first.equations 1)
    (hP : 0 < P) (hB : B ∣ P)
    (T : Finset (FinPlace L)) (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (m : ℕ) (hm : 0 < m) (x : X.pt L) (e : K →+* L) (hx : (π.pt x).toRingHom = e)
    (t : Fin n → L)
    (ht : ∀ v : FinPlace L, v ∉ T → v.valuation L (m : L) = 1 →
      ∀ i, v.valuation L (t i) ≤ 1)
    (hp : ∀ j w, first.embedding.Rep x w → w j = 1 →
      ∀ p ∈ ps j, p.eval₂ e (Sum.elim t w) = 0) :
    Contact.count (π := π) (D := A) (Sum.inr first) x ≤ Real.log m + ∑ v ∈ T, primeWeight v := by
  refine boundary_count (Sum.inr first) x T m hm ?_
  intro v hv hu hit
  have hlt := contact_of_patchBound first hb v (patch_unit_outside hP hB hT v hv)
    e t (ht v hv hu) x hx hp hit
  rw [MvPolynomial.eval₂_one,map_one] at hlt
  exact lt_irrefl _ hlt

theorem boundary_of_orbit {α : Type} [Fintype α] (first : Homogeneous π A)
    {ps : Fin first.embedding.n → List (MvPolynomial (Fin n ⊕ Fin first.embedding.n) K)}
    {B P : ℕ} (hb : PatchBound B ps first.equations 1)
    (hP : 0 < P) (hB : B ∣ P)
    (T : Finset (FinPlace L)) (hT : ∀ v : FinPlace L, v.resPrime.val ∣ P → v ∈ T)
    (m : ℕ) (hm : 0 < m) (x : X.pt L) (e : K →+* L) (hx : (π.pt x).toRingHom = e)
    (r : (Bool × Option α) ≃ Fin n) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hu : ∀ v : FinPlace L, v ∉ T → ∀ j, v.abv (e (g j)) = 1)
    (hp : ∀ j w, first.embedding.Rep x w → w j = 1 →
      ∀ p ∈ ps j, p.eval₂ e (Sum.elim (patchOrbit e g hg m ∘ r.symm) w) = 0) :
    Contact.count (π := π) (D := A) (Sum.inr first) x ≤ Real.log m + ∑ v ∈ T, primeWeight v :=
  boundary_of_patches first hb hP hB T hT m hm x e hx (patchOrbit e g hg m ∘ r.symm)
    (fun v hv ht i => patchOrbit_integral e g hg m hm v ht (hu v hv) (r.symm i)) hp

end Q474.Counter

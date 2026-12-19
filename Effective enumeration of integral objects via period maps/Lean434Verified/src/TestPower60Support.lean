import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Noetherian.Basic

/-! A single power annihilating the sheaf, and support on the closed fibre. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
set_option autoImplicit false

variable {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A) (I : Ideal A)

/-- Maximality is retained for the closed-point interface; the power bound only
uses finite generation of `I`, not any finiteness assumption on `M`. -/
theorem uniform_power [IsNoetherianRing A] (maxi : I.IsMaximal) (M : ModSh.{0,0,0} Z.𝒪)
    (kill : ∀ s ∈ I, ∃ n : ℕ, M.smulEnd (f.spSections (s ^ n)) = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ r ∈ I ^ N, M.smulEnd (f.spSections r) = 0 := by
  have _ := maxi
  let J : Ideal A := ⨅ x : Z, (Module.annihilator (Z.𝒪 x) (M x)).comap (f.spStalk x)
  have mem (r : A) : r ∈ J ↔ M.smulEnd (f.spSections r) = 0 := by
    simp only [J, Ideal.mem_iInf, Ideal.mem_comap, Module.mem_annihilator]
    constructor
    · intro h
      ext x : 2
      exact LinearMap.ext (h x)
    · intro h x m
      exact congrArg (fun u : M.Hom M ↦ u x m) h
  have rad : I ≤ J.radical := by
    intro s hs
    obtain ⟨n, hn⟩ := kill s hs
    exact ⟨n, (mem _).mpr hn⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian I)
  refine ⟨k + 1, Nat.succ_pos _, fun r hr ↦ (mem r).mp (hk ?_)⟩
  exact Ideal.pow_le_pow_right (Nat.le_succ k) hr

/-- The actual stalk support lies over the closed point `I`. No Noetherian
hypothesis is needed for this: a single scalar invertible at `x` suffices. -/
theorem support (maxi : I.IsMaximal) (M : ModSh.{0,0,0} Z.𝒪)
    (kill : ∀ s ∈ I, ∃ n : ℕ, M.smulEnd (f.spSections (s ^ n)) = 0) :
    {x : Z | Nontrivial (M x)} ⊆ f ⁻¹' ({⟨I, maxi.isPrime⟩} : Set (Sp A)) := by
  intro x hx
  have : Nontrivial (M x) := hx
  obtain ⟨m, hm⟩ := exists_ne (0 : M x)
  change f x = (⟨I, maxi.isPrime⟩ : Sp A)
  apply PrimeSpectrum.ext
  refine (maxi.eq_of_le (f x).isPrime.ne_top ?_).symm
  intro s hs
  by_contra h
  obtain ⟨n, hn⟩ := kill s hs
  have hu : IsUnit (f.spStalk x s) :=
    ((Sp.raw_unit_iff (f x) s).mpr h).map (f.mapOs x)
  have hu' : IsUnit (f.spStalk x (s ^ n)) := by rw [map_pow]; exact hu.pow n
  apply hm
  apply hu'.smul_eq_zero.mp
  exact congrArg (fun u : M.Hom M ↦ u x m) hn

#print axioms uniform_power
#print axioms support
end Q478.Power60

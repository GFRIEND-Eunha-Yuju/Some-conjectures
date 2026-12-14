import Q473.Main.Points
noncomputable section
namespace Q473.Main
open Q473.Fields Q473.Variety

structure Member (g d : ℕ) where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  variety : AbelianVariety K
  dimension : variety.dim = g
  degree : Module.finrank ℚ K ≤ d
  nonCM : NoGeometricCMFactor variety

attribute [instance] Member.field Member.numberField
variable {g d : ℕ}

def Supported (g d B : ℕ) : Prop :=
  ∀ i : Member g d, ∀ p : ℕ, p.Prime → ∀ x : i.variety.Points,
    x ≠ 0 → p • x = 0 → ∀ h, fixedAt (action i.variety) h x → p ≤ B

def Primary (g d p h e : ℕ) : Prop :=
  ∀ i : Member g d, ∀ k : ℕ, ∀ x : i.variety.Points,
    fixedAt (action i.variety) h x → (p ^ k) • x = 0 → (p ^ e) • x = 0

theorem supported_apply {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {B : ℕ} (hb : Supported A.dim d B) (p : ℕ) [Fact p.Prime]
    (hCM : NoGeometricCMFactor A) (hd : Module.finrank ℚ K ≤ d)
    (x : A.Points) (hx : x ≠ 0) (ht : p • x = 0)
    (hsol : ∃ h : ℕ, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) :
    p ≤ B := by
  obtain ⟨h, hf⟩ := hsol
  exact hb {K := K, variety := A, dimension := rfl, degree := hd, nonCM := hCM}
    p Fact.out x hx ht h hf
theorem uniform_prime_support {B : ℕ} (hb : Supported g d B)
    (ho : ∀ i : Member g d, ∀ x : i.variety.Points,
      IsOpen {σ : Gal i.K | σ • x = x}) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
        A.dim = g → Module.finrank ℚ K ≤ d → NoGeometricCMFactor A →
        ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : A.Points,
          x ∈ torsionOver A (solvableClosure K) → p • x = 0 → x = 0 := by
  refine ⟨(Finset.range (B+1)).filter Nat.Prime, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  intro K _ _ A hg hd hcm p hp hnot x hx hk
  let i : Member g d := {K := K, variety := A, dimension := hg, degree := hd, nonCM := hcm}
  obtain ⟨h, hfix⟩ := solvable_fixes_point A x (ho i x) hx
  by_contra hn
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hb i p hp x hn hk h hfix)), hp⟩)

end Q473.Main

import Q472.Univariate.EffectiveHeight
import Q472.Univariate.EffectiveRoots
import Q472.Univariate.EffectiveCost
import Q472.Univariate.EffectiveSlope
import Q472.Univariate.Period
import Q472.Univariate.Search

/-! One numerical limit shared by all coordinates on all residues.
The reciprocal-height estimate can use a separate table. -/
namespace Q472.Univariate.EffectiveLimit

open Q472.Arithmetic Q472.Height.Blocks

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

def upper (xs : List K) : ℕ := Catalog.limit (Entries.table [] xs)

def limit (xs : List K) (d w H t L : ℕ) : ℕ :=
  Bound.cutoff (EffectiveRoots.bound (upper xs) d) L
    (EffectiveCost.bound (upper xs) d w H t)

def Projective (K : Type*) [Field K] [NumberField K] (t H : ℕ) : Prop :=
  ∀ s : Finset Kˣ, s.card ≤ t →
    ∀ (v : ↥s → Kˣ) (b : Finset ↥s), IsMinimal v b →
      blockHeight v b ≤ (H : ℝ) * (1 + (FinitePlaces.standard K).count v b)

def Lower (xs : List K) (L : ℕ) : Prop :=
  ∀ u : Kˣ, (u : K) ∈ xs → ¬ IsOfFinOrder u →
    1 ≤ (L : ℝ) * Q472.Height.NumberField.height u

theorem normal [Normal ℚ K] (autos : List (K →ₐ[ℚ] K)) (hτ : ∀ τ, τ ∈ autos)
    (xs : List K) (w : ℕ) (hw : Module.finrank ℚ K ≤ w) :
    Lower xs (EffectiveSlope.bound (Catalog.limit (Entries.table autos xs)) w) :=
  EffectiveSlope.one_le autos hτ xs w hw

theorem zero_le (σ : K →+* ℂ) (xs : List K) (d w H t L : ℕ)
    (hw : Module.finrank ℚ K ≤ w) (hheight : Projective K t H) (hlow : Lower xs L)
    (s : Finset Kˣ) (p : Kˣ → Polynomial K) (hs : s.Nonempty)
    (ht : s.card ≤ t)
    (hb : ∀ u ∈ s, (u : K) ∈ xs)
    (hr : ∀ u ∈ s, ∀ v ∈ s, ((u / v : Kˣ) : K) ∈ xs)
    (hc : ∀ u ∈ s, ∀ k ≤ d, (p u).coeff k ∈ xs)
    (hd : ∀ u ∈ s, (p u).natDegree ≤ d)
    (hp : ∀ u ∈ s, p u ≠ 0)
    (hnt : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ IsOfFinOrder (u / v))
    (n : ℕ) (hz : (∑ u ∈ s, (p u).eval (n : K) * (u : K) ^ n) = 0) :
    n ≤ limit xs d w H t L := by
  have he (u : Kˣ) (hu : u ∈ s) (m : ℕ) (hm : (p u).eval (m : K) = 0) :
      m ≤ EffectiveRoots.bound (upper xs) d :=
    EffectiveRoots.natRoot_le_bound σ (p u) (hp u hu) (hd u hu) xs (hc u hu) [] hm
  have hcost := EffectiveCost.majorant_le [] xs d w H t hw s p ht hb hc hd
  have hblock := EffectiveHeight.block s p _ H _ he (hheight _ ht) hcost
  unfold limit
  exact Bound.zero_le hs
    (fun u hu v hv hne => hlow (u / v) (hr u hu v hv) (hnt u hu v hv hne))
    he hblock n hz

end Q472.Univariate.EffectiveLimit

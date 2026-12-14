import Q472.Arithmetic.Entries
import Q472.Arithmetic.FinitePlaces
import Q472.Univariate.Arithmetic

/-!
# An integer majorant for the one-variable height estimate

The coefficient table covers the bases and all polynomial coefficients
through degree d. The same bound works for any subsupport of size at most t.
The constant h for minimal zero sums is supplied separately.
-/

namespace Q472.Univariate.EffectiveCost

open Q472.Arithmetic

def bound (m d w h t : ℕ) : ℕ :=
  Safe.numerator (Certificates.heightLimit m w) d w h t

variable {K : Type*} [Field K] [NumberField K]

private theorem estimate {I P : Type*} [Fintype I] (S : Places K P)
    (x : I → Kˣ) (p : I → Polynomial K) (B d w h t : ℕ)
    (hw : _root_.Height.totalWeight K ≤ w) (ht : Fintype.card I ≤ t)
    (hx : ∀ i, _root_.Height.logHeight₁ (x i : K) ≤ (B : ℝ))
    (hp : ∀ i k, _root_.Height.logHeight₁ ((p i).coeff k) ≤ (B : ℝ))
    (hd : ∀ i, (p i).natDegree ≤ d) :
    Q472.Univariate.Arithmetic.majorant S x p h ≤ Safe.numerator B d w h t := by
  have hcoeff := CostBound.coeff_le p hw hd hp
  have hcost := BadBound.cost_le S x p hx hcoeff
  refine le_trans (b := Safe.numerator B d w h (Fintype.card I)) ?_ ?_
  · unfold Q472.Univariate.Arithmetic.majorant
    apply Nat.ceil_le.mpr
    simp only [Safe.numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    push_cast at hcoeff hcost
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hcost) (Nat.cast_nonneg h)) hcoeff) hcoeff
  · have he := Nat.mul_le_mul_right (CostBound.poly B d w) ht
    have hb := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 ht)
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left h
      (Nat.add_le_add (le_refl 1) (Nat.add_le_add hb (Nat.mul_le_mul_left 2 he)))) he) he

theorem majorant_le [DecidableEq K] (autos : List (K →ₐ[ℚ] K)) (xs : List K)
    (d w h t : ℕ) (hw : Module.finrank ℚ K ≤ w)
    (s : Finset Kˣ) (p : Kˣ → Polynomial K) (hs : s.card ≤ t)
    (hb : ∀ u ∈ s, (u : K) ∈ xs)
    (hc : ∀ u ∈ s, ∀ k ≤ d, (p u).coeff k ∈ xs)
    (hd : ∀ u ∈ s, (p u).natDegree ≤ d) :
    Q472.Univariate.Arithmetic.majorant (FinitePlaces.standard K)
      (fun i : ↥s => i.val) (fun i : ↥s => p i.val) h ≤
      bound (Catalog.limit (Entries.table autos xs)) d w h t := by
  have hweight : _root_.Height.totalWeight K ≤ w := by
    rw [NumberField.totalWeight_eq_finrank]
    exact hw
  have hcard : Fintype.card ↥s ≤ t := by simpa using hs
  refine estimate (FinitePlaces.standard K) (fun i : ↥s => i.val)
    (fun i : ↥s => p i.val) (Certificates.heightLimit (Catalog.limit
      (Entries.table autos xs)) w) d w h t hweight hcard ?_ ?_
    (fun i => hd i.val i.property)
  · intro i
    exact Certificates.upper hweight (Entries.upper_cert (autos := autos) (hb i.val i.property))
  · intro i k
    exact Certificates.upper hweight (Catalog.upper_coeff (Entries.table autos xs)
      (p i.val) (hd i.val i.property)
      (fun j hj => Entries.upper_cert (autos := autos) (hc i.val i.property j hj)) k)

end Q472.Univariate.EffectiveCost

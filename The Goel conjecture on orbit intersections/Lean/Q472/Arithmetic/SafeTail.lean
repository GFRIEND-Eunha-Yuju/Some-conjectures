import Q472.Arithmetic.Certificates
import Q472.Arithmetic.Safe

/-!
# A computable tail bound from integer data

The parameters are an integer coefficient and denominator limit N,
a degree limit d, an upper bound w on the field degree, an integer
zero-sum constant h, and the two root counts. Only natural arithmetic
is performed by the bound. The field and its embeddings occur in the
proof that certificates justify the input limits.
-/

namespace Q472.Arithmetic.SafeTail

open Q472.Arithmetic.Certificates

def bound (N d w h t u : ℕ) : ℕ :=
  Safe.square (heightLimit N w) (N + 1) d w (reciprocalLimit N w) h t u

variable {K I J : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]

structure Cross (σ : K →+* ℂ) (N d : ℕ) (p : Polynomial K) : Prop where
  degree : p.natDegree ≤ d
  coeff : ∀ k, Upper N (p.coeff k)
  value : ∀ k, Annihilator N (σ (p.coeff k))
  inverse : ∀ k, Annihilator N ((σ (p.coeff k))⁻¹)

structure Data (σ : K →+* ℂ) (N d : ℕ) (a : I → Kˣ) (b : J → Kˣ)
    (i : I) (j : J) (p q : I → J → Polynomial K) (r : I ⊕ J → Polynomial K) : Prop where
  left : ∀ u, Upper N (a u : K)
  right : ∀ v, Upper N (b v : K)
  first : Lower N (a i)
  second : Lower N (b j)
  leftRatio : ∀ u v, u ≠ v → Lower N (a u / a v)
  rightRatio : ∀ u v, u ≠ v → Lower N (b u / b v)
  firstCross : ∀ u v, Cross σ N d (p u v)
  secondCross : ∀ u v, Cross σ N d (q u v)
  degree : ∀ z, (r z).natDegree ≤ d
  coeff : ∀ z k, Upper N ((r z).coeff k)

/-- Every index pair above this integer square passes the size test of
Tail.matching. No real comparisons enter the executable bound. -/
theorem bound_le {σ : K →+* ℂ} {N d w h : ℕ} {a : I → Kˣ} {b : J → Kˣ}
    {i : I} {j : J} {p q : I → J → Polynomial K} {r : I ⊕ J → Polynomial K}
    (data : Data σ N d a b i j p q r) (hw : Module.finrank ℚ K ≤ w)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    {H : ℝ} (hH : H ≤ (h : ℝ)) :
    Tail.bound σ a b i j p q r H ≤ bound N d w h (Fintype.card I) (Fintype.card J) := by
  have hweight : _root_.Height.totalWeight K ≤ w := by
    rw [NumberField.totalWeight_eq_finrank]
    exact hw
  have hwpos : 0 < w := lt_of_lt_of_le Module.finrank_pos hw
  have hpos : 0 < reciprocalLimit N w := Nat.mul_pos hwpos (Nat.succ_pos _)
  exact Safe.bound_le σ a b i j p q r (B := heightLimit N w) (A := N + 1) (d := d)
    hweight hH (Nat.succ_pos N) hpos
    (fun u => upper hweight (data.left u)) (fun v => upper hweight (data.right v))
    (lower hw ha data.first) (lower hw hb data.second)
    (fun u v huv => lower hw (hl u v huv) (data.leftRatio u v huv))
    (fun u v huv => lower hw (hr u v huv) (data.rightRatio u v huv))
    (fun u v => (data.firstCross u v).degree)
    (fun u v => (data.secondCross u v).degree) data.degree
    (fun u v k => upper hweight ((data.firstCross u v).coeff k))
    (fun u v k => upper hweight ((data.secondCross u v).coeff k))
    (fun z k => upper hweight (data.coeff z k))
    (fun u v k => Certificates.norm_le ((data.firstCross u v).value k))
    (fun u v k => Certificates.norm_le ((data.firstCross u v).inverse k))
    (fun u v k => Certificates.norm_le ((data.secondCross u v).value k))
    (fun u v k => Certificates.norm_le ((data.secondCross u v).inverse k))

end Q472.Arithmetic.SafeTail

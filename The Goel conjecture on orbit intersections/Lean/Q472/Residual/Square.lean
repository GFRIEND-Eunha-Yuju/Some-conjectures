import Q472.Arithmetic.TensorEntries
import Q472.Encoding.Tail
import Q472.Residual.BatchDegree
import Q472.Residual.EncodedList

/-!
An executable upper bound for the common exceptional square. Each
encoding is evaluated from coefficient lists. An upper bound on the
degree is computed before building the integer height certificates.
Only the proof uses the complex embedding and polynomial semantics.
-/

namespace Q472.Residual.Square

open Q472.FieldModel Q472.Arithmetic

variable {K I J : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Fintype I] [Fintype J] {d : ℕ}

def coeffs (l : List K) (k : ℕ) : K := l[k]?.getD 0

theorem coeffs_eq (l : List K) : (Lists.poly l).coeff = coeffs l :=
  funext (Lists.coeff_poly l)

def single (F : Frame K) (us : List I) (vs : List J) (a : I → Kˣ) (b : J → Kˣ)
    (p q : I → J → List K) (r : I ⊕ J → List K) (w h : ℕ) : ℕ :=
  TensorEntries.square F us vs (BatchDegree.bound us vs p q r) w h
    (Fintype.card I) (Fintype.card J) a b
    (fun i j => coeffs (p i j)) (fun i j => coeffs (q i j)) (fun z => coeffs (r z))

theorem single_le (F : Frame K) (us : List I) (vs : List J) (a : I → Kˣ) (b : J → Kˣ)
    (p q : I → J → List K) (r : I ⊕ J → List K) (w h : ℕ)
    (σ : K →+* ℂ) (hu : ∀ i, i ∈ us) (hv : ∀ j, j ∈ vs)
    (i : I) (j : J) (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (hw : Module.finrank ℚ K ≤ w) {H : ℝ} (hH : H ≤ (h : ℝ)) :
    Arithmetic.Tail.bound σ a b i j (fun u v => Lists.poly (p u v))
      (fun u v => Lists.poly (q u v)) (fun z => Lists.poly (r z)) H ≤
      single F us vs a b p q r w h := by
  obtain ⟨hp, hq, hd⟩ := BatchDegree.bound_spec us vs p q r hu hv
  simpa only [single, coeffs_eq] using
    TensorEntries.bound_le (a := a) (b := b) (d := BatchDegree.bound us vs p q r)
      (w := w) (h := h) F σ hu hv i j ha hb hl hr
      (fun u v => Lists.poly (p u v)) (fun u v => Lists.poly (q u v))
      (fun z => Lists.poly (r z)) hp hq hd hw hH

def bound (F : Frame K) (coords : List (Fin d)) (us : List I) (vs : List J)
    (a : I → Kˣ) (b : J → Kˣ) (p q : I → J → List K)
    (P : I → Fin d → List K) (Q : J → Fin d → List K) (w h : ℕ) : ℕ :=
  Encoding.Enumerate.scanBound (Fintype.card I + Fintype.card J) coords
    (fun weights => single F us vs a b p q (EncodedList.code P Q weights) w h)

theorem bound_le (F : Frame K) (coords : List (Fin d)) (us : List I) (vs : List J)
    (a : I → Kˣ) (b : J → Kˣ) (p q : I → J → List K)
    (P : I → Fin d → List K) (Q : J → Fin d → List K) (w h : ℕ)
    (σ : K →+* ℂ) (hu : ∀ i, i ∈ us) (hv : ∀ j, j ∈ vs)
    (i : I) (j : J) (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (hw : Module.finrank ℚ K ≤ w) {H : ℝ} (hH : H ≤ (h : ℝ)) :
    Encoding.Tail.bound coords σ a b i j (fun u v => Lists.poly (p u v))
      (fun u v => Lists.poly (q u v)) (fun u l => Lists.poly (P u l))
      (fun v l => Lists.poly (Q v l)) H ≤ bound F coords us vs a b p q P Q w h := by
  unfold bound
  apply Encoding.Tail.bound_le_scan
  intro weights _
  have he : (fun z => Lists.poly (EncodedList.code P Q weights z)) =
      Encoding.Family.polynomials (fun u l => Lists.poly (P u l))
        (fun v l => Lists.poly (Q v l)) weights :=
    funext (EncodedList.code_spec P Q weights)
  rw [← he]
  exact single_le F us vs a b p q (EncodedList.code P Q weights) w h
    σ hu hv i j ha hb hl hr hw hH

end Q472.Residual.Square

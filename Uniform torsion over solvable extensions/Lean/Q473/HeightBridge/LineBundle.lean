import Q473.HeightBridge.Residue
import Q473.HeightBridge.Big

/-!
# Line bundles on an integral variety in generic trivializations

Each chart ring and intersection ring is viewed inside the function field.
The canonical and hyperplane frames are measured relative to fixed generic
frames. Their ratios are units on intersections. Global sections are the
rational coefficients that are regular in every local frame.
-/

namespace Q473.Height

noncomputable section

structure LineAtlas (k F A : Type*) [Field k] [Field F] [Algebra k F] where
  chart : A → Subalgebra k F
  overlap : A → A → Subalgebra k F
  left : ∀ a b, chart a ≤ overlap a b
  right : ∀ a b, chart b ≤ overlap a b
  J : A → F
  H : A → F
  J_ne : ∀ a, J a ≠ 0
  H_ne : ∀ a, H a ≠ 0
  J_unit : ∀ a b, J a / J b ∈ overlap a b ∧ J b / J a ∈ overlap a b
  H_unit : ∀ a b, H a / H b ∈ overlap a b ∧ H b / H a ∈ overlap a b

namespace LineAtlas

variable {k F A D : Type*} [Field k] [Field F] [Algebra k F]
    (L : LineAtlas k F A)

/-- The intersection in the function field of the local free modules of rank one. -/
def sectionSpace (frame : A → F) : Submodule k F where
  carrier := {z | ∀ a, z / frame a ∈ L.chart a}
  zero_mem' := by intro a; rw [zero_div]; exact (L.chart a).zero_mem
  add_mem' := by
    intro z w hz hw a
    rw [add_div]
    exact (L.chart a).add_mem (hz a) (hw a)
  smul_mem' := by
    intro r z hz a
    rw [Algebra.smul_def, mul_div_assoc]
    exact (L.chart a).mul_mem ((L.chart a).algebraMap_mem r) (hz a)

/-- The transition functions for any nonzero generic frames satisfy
the cocycle identity in the function field. -/
theorem frame_cocycle (frame : A → F) (hne : ∀ a, frame a ≠ 0) (a b c : A) :
    (frame a / frame b) * (frame b / frame c) = frame a / frame c := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ (hne b)]

/-- A compatible family of local sections glues to one and only one
global coefficient. Every chart contains the generic point. -/
theorem glue [Nonempty A] (frame : A → F) (hne : ∀ a, frame a ≠ 0)
    (localSection : ∀ a, ↥(L.chart a))
    (compatible : ∀ a b, (localSection b).val =
      (localSection a).val * (frame a / frame b)) :
    ∃! z : ↥(L.sectionSpace frame), ∀ a, z.val / frame a = (localSection a).val := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have h (b : A) : (localSection a).val * frame a / frame b = (localSection b).val := by
    rw [mul_div_assoc]
    exact (compatible a b).symm
  have hmem : (localSection a).val * frame a ∈ L.sectionSpace frame := by
    intro b
    rw [h b]
    exact (localSection b).property
  refine ⟨⟨_, hmem⟩, h, ?_⟩
  intro z hz
  apply Subtype.ext
  exact (div_eq_iff (hne a)).mp (hz a)

/-- Coordinates in a fixed generic trivialization give compatible
local sections on all overlaps. -/
theorem compatible_of_section (frame : A → F) (hne : ∀ a, frame a ≠ 0)
    (z : ↥(L.sectionSpace frame)) (a b : A) :
    z.val / frame b = z.val / frame a * (frame a / frame b) := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ (hne a)]

def Hyper : Submodule k F := L.sectionSpace L.H

def V (m : ℕ) : Submodule k F := L.sectionSpace (fun a => L.J a ^ m)

def T (m : ℕ) : Submodule k F := L.sectionSpace (fun a => L.J a ^ m / L.H a)

def sections (x : D → ↥L.Hyper) (j : D) : F := (x j).val

def scale (m : ℕ) : ↥(L.T m) →ₗ[k] F := (L.T m).subtype

theorem injective (m : ℕ) : Function.Injective (L.scale m) := Subtype.val_injective

theorem chart_product (m : ℕ) (t : ↥(L.T m)) (x : ↥L.Hyper) (a : A) :
    L.scale m t * x.val / L.J a ^ m =
      (t.val / (L.J a ^ m / L.H a)) * (x.val / L.H a) := by
  change t.val * x.val / L.J a ^ m = _
  have h := L.H_ne a
  have h' := pow_ne_zero m (L.J_ne a)
  field_simp

theorem regular_product (m : ℕ) (t : ↥(L.T m)) (x : ↥L.Hyper) (a : A) :
    L.scale m t * x.val / L.J a ^ m ∈ L.chart a := by
  rw [L.chart_product m t x a]
  exact (L.chart a).mul_mem (t.property a) (x.property a)

/-- Multiplication by a hyperplane section from mK-H to mK. -/
def incl (σ : ↥L.Hyper) (m : ℕ) : ↥(L.T m) →ₗ[k] ↥(L.V m) where
  toFun t := ⟨L.scale m t * σ.val, L.regular_product m t σ⟩
  map_add' t u := by
    apply Subtype.ext
    change L.scale m (t + u) * σ.val = L.scale m t * σ.val + L.scale m u * σ.val
    rw [map_add, add_mul]
  map_smul' r t := by
    apply Subtype.ext
    change L.scale m (r • t) * σ.val = r • (L.scale m t * σ.val)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc]

theorem incl_injective (σ : ↥L.Hyper) (hσ : σ.val ≠ 0) (m : ℕ) :
    Function.Injective (L.incl σ m) := by
  intro t u h
  apply L.injective m
  apply mul_right_cancel₀ hσ
  exact congrArg (fun v : ↥(L.V m) => v.val) h

/-- The local coefficient of the product is a regular function. -/
def coeff (x : D → ↥L.Hyper) (m : ℕ) (t : ↥(L.T m)) (a : A) (j : D) :
    ↥(L.chart a) :=
  ⟨L.scale m t * L.sections x j / L.J a ^ m, L.regular_product m t (x j) a⟩

theorem chart_identity (x : D → ↥L.Hyper) (m : ℕ) (t : ↥(L.T m)) (a : A) (j : D) :
    (L.coeff x m t a j).val * L.J a ^ m = L.scale m t * L.sections x j :=
  div_mul_cancel₀ _ (pow_ne_zero m (L.J_ne a))

theorem change_chart (x : D → ↥L.Hyper) (m : ℕ) (t : ↥(L.T m)) (a b : A) (j : D) :
    (L.coeff x m t b j).val = (L.coeff x m t a j).val * (L.J a / L.J b) ^ m := by
  apply mul_right_cancel₀ (pow_ne_zero m (L.J_ne b))
  rw [L.chart_identity, mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero m (L.J_ne b)),
    L.chart_identity]

theorem overlap_regular (m : ℕ) (a b : A) :
    (L.J a / L.J b) ^ m ∈ L.overlap a b ∧
    (L.J b / L.J a) ^ m ∈ L.overlap a b ∧
    (L.J a / L.J b) ^ m * (L.J b / L.J a) ^ m = 1 := by
  refine ⟨(L.overlap a b).pow_mem (L.J_unit a b).1 m,
    (L.overlap a b).pow_mem (L.J_unit a b).2 m, ?_⟩
  have h : L.J a / L.J b * (L.J b / L.J a) = 1 := by
    have ha := L.J_ne a
    have hb := L.J_ne b
    field_simp
  rw [← mul_pow, h, one_pow]

theorem twisted_transition (m : ℕ) (a b : A) :
    (L.J a ^ m / L.H a) / (L.J b ^ m / L.H b) ∈ L.overlap a b := by
  have he : (L.J a ^ m / L.H a) / (L.J b ^ m / L.H b) =
      (L.J a / L.J b) ^ m * (L.H b / L.H a) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [he]
  exact (L.overlap a b).mul_mem (L.overlap_regular m a b).1 (L.H_unit a b).2

/-- Locally vanishing modulo the hyperplane equation. The multiplier is
required to lie in the chart ring, even when the divisor is nonreduced. -/
def vanishing (σ : ↥L.Hyper) (m : ℕ) : Submodule k ↥(L.V m) where
  carrier := {s | ∀ a, ∃ r ∈ L.chart a, s.val / L.J a ^ m = r * (σ.val / L.H a)}
  zero_mem' := by
    intro a
    refine ⟨0, (L.chart a).zero_mem, ?_⟩
    change (0 : F) / _ = _
    rw [zero_div, zero_mul]
  add_mem' := by
    intro s z hs hz a
    obtain ⟨r, hr, er⟩ := hs a
    obtain ⟨w, hw, ew⟩ := hz a
    refine ⟨r + w, (L.chart a).add_mem hr hw, ?_⟩
    change (s.val + z.val) / L.J a ^ m = _
    rw [add_div, er, ew, add_mul]
  smul_mem' := by
    intro c s hs a
    obtain ⟨r, hr, er⟩ := hs a
    refine ⟨algebraMap k F c * r,
      (L.chart a).mul_mem ((L.chart a).algebraMap_mem c) hr, ?_⟩
    change (c • s.val) / L.J a ^ m = _
    rw [Algebra.smul_def, mul_div_assoc, er, mul_assoc]

/-- Restriction to the hyperplane, with codomain the extendable sections. -/
abbrev W (σ : ↥L.Hyper) (m : ℕ) := ↥(L.V m) ⧸ L.vanishing σ m

def restrict (σ : ↥L.Hyper) (m : ℕ) : ↥(L.V m) →ₗ[k] L.W σ m :=
  (L.vanishing σ m).mkQ

theorem range_incl (σ : ↥L.Hyper) (hσ : σ.val ≠ 0) (m : ℕ) :
    LinearMap.range (L.incl σ m) = L.vanishing σ m := by
  apply Submodule.ext
  intro s
  constructor
  · rintro ⟨t, rfl⟩ a
    exact ⟨_, t.property a, L.chart_product m t σ a⟩
  · intro hs
    have ht : s.val / σ.val ∈ L.T m := by
      intro a
      obtain ⟨r, hr, er⟩ := hs a
      have he : (s.val / σ.val) / (L.J a ^ m / L.H a) = r := by
        apply mul_right_cancel₀ (div_ne_zero hσ (L.H_ne a))
        rw [← er]
        have ha := L.H_ne a
        have hb := pow_ne_zero m (L.J_ne a)
        field_simp
      rw [he]
      exact hr
    refine ⟨⟨s.val / σ.val, ht⟩, ?_⟩
    apply Subtype.ext
    exact div_mul_cancel₀ s.val hσ

theorem exactness (σ : ↥L.Hyper) (hσ : σ.val ≠ 0) (m : ℕ) :
    LinearMap.range (L.incl σ m) = LinearMap.ker (L.restrict σ m) := by
  rw [L.range_incl σ hσ m]
  exact (Submodule.ker_mkQ _).symm

/-- A genuine restriction map to all hyperplane sections is detected by
vanishing of its coefficients modulo the local equations. -/
theorem exactness_of_local_test (σ : ↥L.Hyper) (hσ : σ.val ≠ 0) (m : ℕ)
    {Y : Type*} [AddCommGroup Y] [Module k Y]
    (ρ : ↥(L.V m) →ₗ[k] Y)
    (test : ∀ s, ρ s = 0 ↔ ∀ a, ∃ r ∈ L.chart a,
      s.val / L.J a ^ m = r * (σ.val / L.H a)) :
    LinearMap.range (L.incl σ m) = LinearMap.ker ρ := by
  rw [L.range_incl σ hσ m]
  apply Submodule.ext
  intro s
  exact (test s).symm

theorem restriction_injection (σ : ↥L.Hyper) (m : ℕ)
    {Y : Type*} [AddCommGroup Y] [Module k Y]
    (ρ : ↥(L.V m) →ₗ[k] Y)
    (test : ∀ s, ρ s = 0 ↔ ∀ a, ∃ r ∈ L.chart a,
      s.val / L.J a ^ m = r * (σ.val / L.H a)) :
    ∃ f : L.W σ m →ₗ[k] Y, Function.Injective f ∧
      ∀ s, f (L.restrict σ m s) = ρ s := by
  have h : L.vanishing σ m ≤ LinearMap.ker ρ := fun s hs => (test s).mpr hs
  let f := (L.vanishing σ m).liftQ ρ h
  refine ⟨f, ?_, fun _ => rfl⟩
  intro x y hxy
  obtain ⟨s, rfl⟩ := (L.vanishing σ m).mkQ_surjective x
  obtain ⟨z, rfl⟩ := (L.vanishing σ m).mkQ_surjective y
  change ρ s = ρ z at hxy
  have hz : s - z ∈ L.vanishing σ m := (test (s - z)).mp (by rw [map_sub, hxy, sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hzero : s - z ∈ LinearMap.ker (L.vanishing σ m).mkQ := by
    rw [Submodule.ker_mkQ]
    exact hz
  exact hzero

/-- Coordinates on an open where the chosen generic hyperplane frame is
itself a local generator. -/
theorem sections_at_point {P : Type*} (x : D → ↥L.Hyper) (R : P → Subring F)
    (φ : ∀ p, R p →+* k) (p : P) (a : A) (hframe : L.H a ∈ R p)
    (localRing : ∀ z : F, z ∈ L.chart a → z ∈ R p) (j : D) :
    L.sections x j ∈ R p ∧
      residueEval R φ (L.sections x j) p =
        residueEval R φ ((x j).val / L.H a) p * residueEval R φ (L.H a) p := by
  have hr := localRing _ ((x j).property a)
  have hprod : (x j).val / L.H a * L.H a = L.sections x j :=
    div_mul_cancel₀ _ (L.H_ne a)
  constructor
  · rw [← hprod]
    exact (R p).mul_mem hr hframe
  · rw [← hprod, residueEval_mul R φ hr hframe]

theorem hsections {P X : Type*} (x : D → ↥L.Hyper) (R : P → Subring F)
    (φ : ∀ p, R p →+* k) (point : P → X) (U : Set X)
    (cover : ∀ p, point p ∈ U → ∃ a, L.H a ∈ R p ∧
      ∀ z : F, z ∈ L.chart a → z ∈ R p) :
    ∀ p, point p ∈ U → ∀ j, L.sections x j ∈ R p ∧
      residueEval R φ (L.sections x j) p = residueEval R φ (x j).val p := by
  intro p hp j
  obtain ⟨a, ha, hloc⟩ := cover p hp
  exact ⟨(L.sections_at_point x R φ p a ha hloc j).1, rfl⟩

theorem regular_ratio {P : Type*} (x : D → ↥L.Hyper) (R : P → Subring F)
    (p : P) (a : A) (localRing : ∀ z : F, z ∈ L.chart a → z ∈ R p)
    (m : ℕ) (t : ↥(L.T m)) (j : D) :
    L.scale m t * L.sections x j / L.J a ^ m ∈ R p :=
  localRing _ (L.coeff x m t a j).property

/-- Growth on the full hyperplane restriction space also bounds the
image of the restriction map. -/
theorem restriction_finrank_le (σ : ↥L.Hyper) (m : ℕ)
    [FiniteDimensional k ↥(L.V m)]
    {Y : Type*} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (ρ : ↥(L.V m) →ₗ[k] Y)
    (test : ∀ s, ρ s = 0 ↔ ∀ a, ∃ r ∈ L.chart a,
      s.val / L.J a ^ m = r * (σ.val / L.H a)) :
    Module.finrank k (L.W σ m) ≤ Module.finrank k Y := by
  obtain ⟨f, hf, _⟩ := L.restriction_injection σ m ρ test
  exact LinearMap.finrank_le_finrank_of_injective hf

set_option maxHeartbeats 800000 in
theorem twisted_of_growth (σ : ↥L.Hyper) (hσ : σ.val ≠ 0)
    [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k ↥(L.V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : ↥(L.T m), L.scale m t ≠ 0 := by
  obtain ⟨m, hm, gap⟩ := growth_dimension_gap n
    (fun m => Module.finrank k ↥(L.V m)) (fun m => Module.finrank k (L.W σ m))
    hc big hyperplane
  obtain ⟨s, hs, hz⟩ := nonzero_restriction_kernel (L.restrict σ m) gap
  have hrange : s ∈ LinearMap.range (L.incl σ m) := by
    rw [L.exactness σ hσ m]
    exact hz
  obtain ⟨t, ht⟩ := hrange
  refine ⟨m, hm, t, ?_⟩
  intro hzero
  have htzero := L.injective m (hzero.trans (map_zero (L.scale m)).symm)
  exact hs (ht.symm.trans (by rw [htzero, map_zero]))

end LineAtlas

end

end Q473.Height

import OAI.AlgebraicGeometry.SectionFields.EffectiveSystems
import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial

/-! Point-ideal orders and the first discrepancy wall on the actual OAI model. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {S X : Scheme.{0}} [IsIntegral S] [IsNoetherian S]

/-- Do not test zero by its order (Mathlib assigns it order zero). -/
def passes (D : WeilDivisor S) (s : Γ(S, ⊤)) : Prop :=
  s = 0 ∨ ∀ E : PrimeDivisor S, 0 ≤ S.ord (S.germToFunctionField ⊤ s) E.1 + D E

lemma ord_eq_zero_iff_basicOpen (hS : ∀ z : S, IsIntegrallyClosed (S.presheaf.stalk z))
    (s : Γ(S, ⊤)) (hs : s ≠ 0) (E : PrimeDivisor S) :
    S.ord (S.germToFunctionField ⊤ s) E.1 = 0 ↔ E.1 ∈ S.basicOpen s := by
  have : IsIntegrallyClosed (S.presheaf.stalk E.1) := hS E.1
  have hf : S.germToFunctionField ⊤ s ≠ 0 :=
    (map_ne_zero_iff _ (S.germToFunctionField_injective _)).mpr hs
  rw [S.mem_basicOpen_top]
  have he := S.algebraMap_germ_eq_germToFunctionField (show E.1 ∈ (⊤ : S.Opens) from trivial) s
  constructor
  · intro h
    obtain ⟨a, hu, ha⟩ := exists_stalk_unit_of_ord_eq_zero S E.1 E.2 _ hf h
    rwa [← (IsFractionRing.injective (S.presheaf.stalk E.1) S.functionField) (ha.trans he.symm)]
  · rintro ⟨u, hu⟩
    rw [← he, ← hu]
    exact ord_eq_zero_of_stalk_unit S E.1 E.2 u

lemma passes_iff (D : WeilDivisor S) (s : Γ(S, ⊤)) (hs : s ≠ 0) :
    passes D s ↔ Units.mk0 (S.germToFunctionField ⊤ s)
      ((map_ne_zero_iff _ (S.germToFunctionField_injective _)).mpr hs) ∈
        divisorialSections S (rationalize S D) := by
  simp [passes, hs, divisorialSections, rationalize]

omit [AlgebraicGeometry.IsNoetherian S] in
lemma pull_nonzero [IsIntegral X] (f : S ⟶ X) [IsDominant f] (s : Γ(X, ⊤))
    (hs : s ≠ 0) : f.appTop s ≠ 0 := by
  intro h
  have he := functionFieldPullback_germ f ⊤ s
  change _ = S.germToFunctionField ⊤ (f.appTop s) at he
  rw [h, map_zero] at he
  exact hs ((map_eq_zero_iff _ (X.germToFunctionField_injective _)).mp
    ((map_eq_zero_iff _ (functionFieldPullback f).injective).mp he))

/-- The order of the actual point ideal on the affine chart, not a chosen weight. -/
def ordersAt (f : S ⟶ X) (x : X) (E : PrimeDivisor S) : Set ℤ :=
  {n | ∃ s : Γ(X, ⊤), s ≠ 0 ∧ x ∉ X.basicOpen s ∧
    S.ord (S.germToFunctionField ⊤ (f.appTop s)) E.1 = n}

lemma separates [IsAffine X] (x : X) (hx : IsClosed ({x} : Set X))
    (y : X) (hy : y ≠ x) :
    ∃ s : Γ(X, ⊤), s ≠ 0 ∧ x ∉ X.basicOpen s ∧ y ∈ X.basicOpen s := by
  let U : X.Opens := ⟨_, hx.isOpen_compl⟩
  obtain ⟨s, h, hs⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := U) ⟨y, hy⟩ trivial
  refine ⟨s, ?_, fun h' ↦ (show x ≠ x from h h') rfl, hs⟩
  rintro rfl
  rw [X.basicOpen_zero] at hs
  exact hs

variable [IsIntegral X] [IsAffine X]

lemma point_orders (f : S ⟶ X) [IsDominant f]
    (hn : ∀ z : S, IsIntegrallyClosed (S.presheaf.stalk z))
    (x : X) (hx : IsClosed ({x} : Set X)) (hxg : genericPoint X ≠ x) :
    ∃ M : WeilDivisor S, ∀ E : PrimeDivisor S,
      IsLeast (ordersAt f x E) (M E) ∧ 0 ≤ M E ∧ (0 < M E ↔ f E.1 = x) := by
  classical
  have hnneg : ∀ E n, n ∈ ordersAt f x E → 0 ≤ n := by
    rintro E n ⟨s, hs, _, rfl⟩
    exact ord_nonneg_of_section S ⊤ _ (pull_nonzero f s hs) E.1 trivial
  have hm : ∀ E, ∃ m : ℤ, IsLeast (ordersAt f x E) m := by
    intro E
    obtain ⟨s, hs, hx', _⟩ := separates x hx _ hxg
    have hne : (ordersAt f x E).Nonempty := ⟨_, s, hs, hx', rfl⟩
    have hbd : BddBelow (ordersAt f x E) := ⟨0, fun n h ↦ hnneg E n h⟩
    exact ⟨_, Int.csInf_mem hne hbd, fun _ h ↦ csInf_le hbd h⟩
  choose m hm using hm
  have hc (E : PrimeDivisor S) : 0 < m E ↔ f E.1 = x := by
    constructor
    · intro hp
      by_contra h
      obtain ⟨s, hs, hx', he⟩ := separates x hx _ h
      have h0 := (ord_eq_zero_iff_basicOpen hn _ (pull_nonzero f s hs) E).mpr
        (by rw [← Scheme.preimage_basicOpen_top]; exact he)
      exact hp.not_ge ((hm E).2 (show (0 : ℤ) ∈ ordersAt f x E from ⟨s, hs, hx', h0⟩))
    · intro h
      refine lt_of_le_of_ne (hnneg E _ (hm E).1) ?_
      obtain ⟨s, hs, hx', he⟩ := (hm E).1
      intro eq
      have hh := (ord_eq_zero_iff_basicOpen hn _ (pull_nonzero f s hs) E).mp
        (he.trans eq.symm)
      rw [← Scheme.preimage_basicOpen_top] at hh
      exact hx' (h ▸ (show f E.1 ∈ X.basicOpen s from hh))
  let U : X.Opens := ⟨_, hx.isOpen_compl⟩
  have : Nonempty U := ⟨⟨genericPoint X, hxg⟩⟩
  have hf := finite_codimOne_outside_open S (f ⁻¹ᵁ U)
  have hfin : (Function.support m).Finite := by
    apply (hf.preimage (Subtype.val_injective (p := fun y : S ↦ Order.coheight y = 1)).injOn).subset
    intro E h
    have h' := (hc E).mp (lt_of_le_of_ne (hnneg E _ (hm E).1) (Ne.symm h))
    exact ⟨E.2, fun hy ↦ (show f E.1 ≠ x from hy) h'⟩
  exact ⟨Finsupp.ofSupportFinite m hfin, fun E ↦ ⟨hm E, hnneg E _ (hm E).1, hc E⟩⟩

section Wall
variable {Y : Scheme.{0}}

/-- Rounded relative divisor, using rational coefficients on the whole model. -/
def rounded (A : RationalWeilDivisor Y) (M : WeilDivisor Y) (t : ℚ) : WeilDivisor Y :=
  (A - t • rationalize Y M).mapRange (fun r ↦ ⌈r⌉) (by simp)

@[simp] lemma rounded_apply (A : RationalWeilDivisor Y) (M : WeilDivisor Y) (t : ℚ)
    (E : PrimeDivisor Y) : rounded A M t E = ⌈A E - t * (M E : ℚ)⌉ := by
  simp [rounded, rationalize]

/-- A first wall on this model; not asserted to compute the lct on an arbitrary model. -/
theorem first_wall (A : RationalWeilDivisor Y) (M : WeilDivisor Y)
    (hA : ∀ E, -1 < A E) (hm : ∀ E, 0 ≤ M E) (hpos : ∃ E, 0 < M E) :
    ∃ c : ℚ, 0 < c ∧ (∃ E, A E - c * (M E : ℚ) = -1) ∧
      (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧
      (∀ t : ℚ, t < c → ∀ E, 0 ≤ rounded A M t E) ∧
      ∀ E, -1 ≤ rounded A M c E ∧
        (rounded A M c E = -1 ↔ A E - c * (M E : ℚ) = -1) ∧
        (rounded A M c E = -1 → 0 < M E) := by
  classical
  obtain ⟨E, he⟩ := hpos
  have ne : M.support.Nonempty := ⟨E, Finsupp.mem_support_iff.mpr he.ne'⟩
  let r (D : PrimeDivisor Y) := (A D + 1) / (M D : ℚ)
  obtain ⟨D, hD, hmin⟩ := M.support.exists_min_image r ne
  have hp (F : PrimeDivisor Y) (hF : F ∈ M.support) : 0 < (M F : ℚ) := by
    exact_mod_cast lt_of_le_of_ne (hm F) (Ne.symm (Finsupp.mem_support_iff.mp hF))
  have hle (F : PrimeDivisor Y) : -1 ≤ A F - r D * (M F : ℚ) := by
    by_cases h : M F = 0
    · simpa [h] using (hA F).le
    have u := Finsupp.mem_support_iff.mpr h
    have v := (le_div_iff₀ (hp F u)).mp (hmin F u)
    linarith
  refine ⟨r D, div_pos (by linarith [hA D]) (hp D hD), ⟨D, ?_⟩, hle, ?_, ?_⟩
  · unfold r
    rw [div_mul_cancel₀ _ (hp D hD).ne']
    ring
  · intro t ht F
    rw [rounded_apply]
    have hv : -1 < A F - t * (M F : ℚ) := by
      by_cases h : M F = 0
      · simpa [h] using hA F
      linarith [hle F, mul_lt_mul_of_pos_right ht (hp F (Finsupp.mem_support_iff.mpr h))]
    have : (-1 : ℤ) < ⌈A F - t * (M F : ℚ)⌉ := Int.lt_ceil.mpr (by simpa using hv)
    omega
  · intro F
    have neg_one : ⌈(-1 : ℚ)⌉ = -1 := by simpa only [Int.cast_neg, Int.cast_one] using
      (Int.ceil_intCast (R := ℚ) (-1))
    have h : -1 ≤ rounded A M (r D) F := by
      rw [rounded_apply]
      have := Int.ceil_mono (hle F)
      simpa only [neg_one] using this
    have heq : rounded A M (r D) F = -1 ↔ A F - r D * (M F : ℚ) = -1 := by
      rw [rounded_apply]
      constructor
      · intro e
        exact le_antisymm (by simpa using (Int.ceil_le.mp e.le)) (hle F)
      · intro e
        rw [e, neg_one]
    refine ⟨h, heq, fun hh ↦ lt_of_le_of_ne (hm F) fun hf ↦ ?_⟩
    have := heq.mp hh
    rw [← hf, Int.cast_zero, mul_zero, sub_zero] at this
    exact (hA F).ne this.symm

end Wall

#print axioms point_orders
#print axioms first_wall
end Q478.Discrepancy56

import OrderComparison

/-!
# Detecting boundary words by real shears

For an ordered product we compute the displacement of a test vector, including
all powers of the product. Only the active meridians need to fix each other's
displacements. A real linear functional can then detect the measured orders
on the transverse disc. The representation may be local to a single chart.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
open Scheme.IdealSheafData
open scoped Topology ENat

namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

namespace BoundaryDetection

variable {G : Type} [Group G] {n : ℕ}

section Displacements

variable {V : Type} [AddCommGroup V] [Module ℝ V] (ρ : G →* Module.End ℝ V) (v : V)

/-- Displacement of the test vector in a real representation. -/
def shift (g : G) : V := ρ g v - v

private theorem shift_mul (g h : G) :
    shift ρ v (g * h) = shift ρ v g + ρ g (shift ρ v h) := by
  simp only [shift, map_mul, Module.End.mul_apply, map_sub]
  abel

private theorem fixes_pow {g : G} {x : V} (k : ℕ) (h : 0 < k → ρ g x = x) :
    ρ (g ^ k) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih (fun _ ↦ h (Nat.succ_pos _)),
      h (Nat.succ_pos _)]

private theorem shift_pow {g : G} (k : ℕ)
    (h : 0 < k → ρ g (shift ρ v g) = shift ρ v g) :
    shift ρ v (g ^ k) = k • shift ρ v g := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    have hf := h (Nat.succ_pos _)
    rw [pow_succ, shift_mul, ih (fun _ ↦ hf), fixes_pow ρ k (fun _ ↦ hf), succ_nsmul]

private theorem word_cons (T : Fin (n + 1) → G) (a : Fin (n + 1) → ℕ) :
    word T a = T 0 ^ a 0 * word (fun i : Fin n ↦ T i.succ) (fun i ↦ a i.succ) := by
  simp only [word, List.ofFn_succ, List.prod_cons]

variable (T : Fin n → G) (a : Fin n → ℕ)

/-- The displacement of the ordered product is additive on the active indices.
The action on the rest of the representation can be noncommutative. -/
theorem shift_word
    (hf : ∀ i, 0 < a i → ∀ j, 0 < a j → ρ (T i) (shift ρ v (T j)) = shift ρ v (T j)) :
    shift ρ v (word T a) = ∑ i, a i • shift ρ v (T i) := by
  induction n with
  | zero => simp [word, shift]
  | succ n ih =>
    rw [word_cons, shift_mul, shift_pow ρ v _ (fun h ↦ hf 0 h 0 h),
      ih _ _ (fun i hi j hj ↦ hf i.succ hi j.succ hj), Fin.sum_univ_succ, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases h : a i.succ = 0
    · simp [h]
    rw [map_nsmul, fixes_pow ρ _ (fun hi ↦ hf 0 hi i.succ (Nat.pos_of_ne_zero h))]

private theorem fixes_word {x : V} (h : ∀ i, 0 < a i → ρ (T i) x = x) :
    ρ (word T a) x = x := by
  have hz (i : Fin n) (hi : 0 < a i) : shift ρ x (T i) = 0 := sub_eq_zero.mpr (h i hi)
  apply sub_eq_zero.mp
  change shift ρ x (word T a) = 0
  rw [shift_word ρ x T a (fun _ _ j hj ↦ by rw [hz j hj, map_zero])]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : a i = 0
  · rw [hi, zero_smul]
  rw [hz i (Nat.pos_of_ne_zero hi), smul_zero]

/-- Exact real displacement of every return power, with the same order of factors
as in the boundary word. No commutation of powers past other factors is used. -/
theorem eval_shift_word_pow (ℓ : V →ₗ[ℝ] ℝ) (d : ℕ)
    (hf : ∀ i, 0 < a i → ∀ j, 0 < a j → ρ (T i) (shift ρ v (T j)) = shift ρ v (T j)) :
    ℓ (shift ρ v (word T a ^ d)) = (d : ℝ) * ∑ i, (a i : ℝ) * ℓ (shift ρ v (T i)) := by
  have hw : ρ (word T a) (shift ρ v (word T a)) = shift ρ v (word T a) := by
    rw [shift_word ρ v T a hf, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : a i = 0
    · simp [hi]
    rw [map_nsmul, fixes_word ρ T a (fun j hj ↦ hf j hj i (Nat.pos_of_ne_zero hi))]
  rw [shift_pow ρ v d (fun _ ↦ hw), shift_word ρ v T a hf]
  simp only [map_nsmul, nsmul_eq_mul, map_sum]

/-- A single strictly positive contribution rules out every positive return. -/
theorem infinite_of_shear (ℓ : V →ₗ[ℝ] ℝ)
    (hf : ∀ i, 0 < a i → ∀ j, 0 < a j → ρ (T i) (shift ρ v (T j)) = shift ρ v (T j))
    (hn : ∀ i, 0 < a i → 0 ≤ ℓ (shift ρ v (T i)))
    (hp : ∃ i, 0 < a i ∧ 0 < ℓ (shift ρ v (T i))) : ¬ IsOfFinOrder (word T a) := by
  obtain ⟨i, hi, ht⟩ := hp
  have hs : 0 < ∑ j, (a j : ℝ) * ℓ (shift ρ v (T j)) := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : a j = 0
      · simp [hj]
      exact mul_nonneg (by positivity) (hn j (Nat.pos_of_ne_zero hj))
    · exact mul_pos (by exact_mod_cast hi) ht
  intro h
  obtain ⟨d, hd, he⟩ := h.exists_pow_eq_one
  have hh : 0 < ℓ (shift ρ v (word T a ^ d)) := by
    rw [eval_shift_word_pow ρ v T a ℓ d hf]
    exact mul_pos (by exact_mod_cast hd) hs
  simp [he, shift] at hh

end Displacements

variable {T : Fin n → G} {φ : Fin n → ℂ → ℂ} {r : ℕ}

/-- Real shear data on precisely the branches through the centre. The test
space, representation and functional can depend on the chosen transverse disc. -/
def HasShear (T : Fin n → G) (φ : Fin n → ℂ → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (ρ : G →* Module.End ℝ V)
    (v : V) (ℓ : V →ₗ[ℝ] ℝ),
    (∀ i, φ i 0 = 0 → ∀ j, φ j 0 = 0 → ρ (T i) (shift ρ v (T j)) = shift ρ v (T j)) ∧
    (∀ i, φ i 0 = 0 → 0 ≤ ℓ (shift ρ v (T i))) ∧
    ∃ i, φ i 0 = 0 ∧ 0 < ℓ (shift ρ v (T i))

namespace HasShear

/-- On a common fixed line no functional has to be supplied. Normalize a dual
vector at the given nonzero fixed vector. Only the action on `v` and `w` matters. -/
theorem of_fixed_line {V : Type} [AddCommGroup V] [Module ℝ V]
    (ρ : G →* Module.End ℝ V) (v w : V) (b : Fin n → ℝ) (hw : w ≠ 0)
    (hf : ∀ i, φ i 0 = 0 → ρ (T i) w = w)
    (he : ∀ i, φ i 0 = 0 → ρ (T i) v = v + b i • w)
    (hn : ∀ i, φ i 0 = 0 → 0 ≤ b i) (hp : ∃ i, φ i 0 = 0 ∧ 0 < b i) :
    HasShear T φ := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hw
  have hs (i : Fin n) (hi : φ i 0 = 0) : shift ρ v (T i) = b i • w := by
    rw [shift, he i hi, add_sub_cancel_left]
  have hv (i : Fin n) (hi : φ i 0 = 0) : ℓ (shift ρ v (T i)) = b i := by
    rw [hs i hi, map_smul, hℓ, smul_eq_mul, mul_one]
  refine ⟨V, inferInstance, inferInstance, ρ, v, ℓ, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [hs j hj, map_smul, hf i hi]
  · intro i hi
    rw [hv i hi]
    exact hn i hi
  · obtain ⟨i, hi, hb⟩ := hp
    exact ⟨i, hi, (hv i hi).symm ▸ hb⟩

/-- For `A (T i) = 1 + N i` it suffices to test the `q`-th column of the mixed
products `N i * N j` and one entry of each `N i`. The usual square-zero ideal
condition `N i * N j = 0` in particular implies the column condition. -/
theorem of_matrix {m : Type} [Fintype m] [DecidableEq m]
    (A : G →* Matrix m m ℝ) (N : Fin n → Matrix m m ℝ) (p q : m)
    (he : ∀ i, φ i 0 = 0 → A (T i) = 1 + N i)
    (hz : ∀ i, φ i 0 = 0 → ∀ j, φ j 0 = 0 → (N i * N j).col q = 0)
    (hn : ∀ i, φ i 0 = 0 → 0 ≤ N i p q) (hp : ∃ i, φ i 0 = 0 ∧ 0 < N i p q) :
    HasShear T φ := by
  let ρ : G →* Module.End ℝ (m → ℝ) := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp A
  let v : m → ℝ := Pi.single q 1
  let ℓ : (m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj p
  have act (i : Fin n) (hi : φ i 0 = 0) (x : m → ℝ) : ρ (T i) x = x + (N i).mulVec x := by
    change (A (T i)).mulVec x = _
    rw [he i hi, Matrix.add_mulVec, Matrix.one_mulVec]
  have hs (i : Fin n) (hi : φ i 0 = 0) : shift ρ v (T i) = (N i).mulVec v := by
    rw [shift, act i hi, add_sub_cancel_left]
  have hv (i : Fin n) (hi : φ i 0 = 0) : ℓ (shift ρ v (T i)) = N i p q := by
    rw [hs i hi, Matrix.mulVec_single_one]
    rfl
  refine ⟨m → ℝ, inferInstance, inferInstance, ρ, v, ℓ, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [hs j hj, act i hi, Matrix.mulVec_mulVec, Matrix.mulVec_single_one (N i * N j),
      hz i hi j hj, add_zero]
  · intro i hi
    rw [hv i hi]
    exact hn i hi
  · obtain ⟨i, hi, ht⟩ := hp
    exact ⟨i, hi, (hv i hi).symm ▸ ht⟩

/-- For block translations `[[1, B i], [0, 1]]` with positive semidefinite
blocks, one nonzero active block suffices. Its nonzero trace selects a common
diagonal test. No entrywise sign assumption on the off-diagonal entries is needed. -/
theorem of_posSemidef_blocks {m : Type} [Fintype m] [DecidableEq m]
    (A : G →* Matrix (m ⊕ m) (m ⊕ m) ℝ) (B : Fin n → Matrix m m ℝ)
    (he : ∀ i, φ i 0 = 0 → A (T i) = Matrix.fromBlocks 1 (B i) 0 1)
    (hs : ∀ i, φ i 0 = 0 → (B i).PosSemidef)
    (hn : ∃ i, φ i 0 = 0 ∧ B i ≠ 0) : HasShear T φ := by
  obtain ⟨i, hi, hne⟩ := hn
  have hp : ∃ p, 0 < B i p p := by
    by_contra! h
    apply hne
    apply (hs i hi).trace_eq_zero_iff.mp
    exact Finset.sum_eq_zero fun j _ ↦ le_antisymm (h j) (hs i hi).diag_nonneg
  obtain ⟨p, hp⟩ := hp
  let N : Fin n → Matrix (m ⊕ m) (m ⊕ m) ℝ := fun j ↦ Matrix.fromBlocks 0 (B j) 0 0
  apply of_matrix A N (Sum.inl p) (Sum.inr p)
  · intro j hj
    rw [he j hj]
    have ho : (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) =
        Matrix.fromBlocks (1 : Matrix m m ℝ) 0 0 (1 : Matrix m m ℝ) := Matrix.fromBlocks_one.symm
    rw [ho, show N j = Matrix.fromBlocks 0 (B j) 0 0 from rfl, Matrix.fromBlocks_add]
    simp
  · intro j _ k _
    have hz : N j * N k = 0 := by simp [N, Matrix.fromBlocks_multiply]
    rw [hz]
    rfl
  · intro j hj
    exact (hs j hj).diag_nonneg (i := p)
  · exact ⟨i, hi, hp⟩

/-- A representation of the ambient group always restricts to the meridian subgroup. -/
theorem localize (h : HasShear T φ) : HasShear (localGenerator T) φ := by
  obtain ⟨V, add, modV, ρ, v, ℓ, hf, hn, hp⟩ := h
  exact ⟨V, add, modV, ρ.comp (Subgroup.closure (Set.range T)).subtype, v, ℓ, hf, hn, hp⟩

/-- The statement is uniform over all multiplicities with the measured support. -/
theorem infinite_of_support (h : HasShear T φ) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i ↔ φ i 0 = 0) : ¬ IsOfFinOrder (word T a) := by
  obtain ⟨V, add, modV, ρ, v, ℓ, hf, hn, i, hi, ht⟩ := h
  exact infinite_of_shear ρ v T a ℓ
    (fun j hj k hk ↦ hf j ((ha j).mp hj) k ((ha k).mp hk))
    (fun j hj ↦ hn j ((ha j).mp hj)) ⟨i, (ha i).mpr hi, ht⟩

/-- Finiteness of the product order rules out a germ with infinite order,
whose `analyticOrderNatAt` would otherwise be zero. -/
theorem infinite_of_orders (h : HasShear T φ) (ha : ∀ i, AnalyticAt ℂ (φ i) 0)
    (hb : analyticOrderAt (∏ j, φ j) 0 ≤ (r : ℕ∞)) :
    ¬ IsOfFinOrder (word T (fun i ↦ analyticOrderNatAt (φ i) 0)) := by
  apply h.infinite_of_support
  intro i
  have hf := (TransverseOrders.orders_of_product ha hb).1 i
  rw [Nat.pos_iff_ne_zero, ← (ha i).analyticOrderAt_ne_zero, ← Nat.cast_analyticOrderNatAt hf]
  exact (Nat.cast_ne_zero (R := ℕ∞)).symm

/-- The local representation need only be defined on the subgroup generated
by the meridians. Injectivity into the ambient group reflects finite order. -/
theorem infinite_of_local_orders (h : HasShear (localGenerator T) φ)
    (ha : ∀ i, AnalyticAt ℂ (φ i) 0) (hb : analyticOrderAt (∏ j, φ j) 0 ≤ (r : ℕ∞)) :
    ¬ IsOfFinOrder (word T (fun i ↦ analyticOrderNatAt (φ i) 0)) := by
  let H := Subgroup.closure (Set.range T)
  let a := fun i ↦ analyticOrderNatAt (φ i) 0
  have he : H.subtype (word (localGenerator T) a) = word T a := map_word H.subtype _ _
  change ¬ IsOfFinOrder (word T a)
  rw [← he, (show Function.Injective H.subtype from Subtype.val_injective).isOfFinOrder_iff]
  exact h.infinite_of_orders ha hb

theorem word_ne_one (h : HasShear (localGenerator T) φ)
    (ha : ∀ i, AnalyticAt ℂ (φ i) 0) (hb : analyticOrderAt (∏ j, φ j) 0 ≤ (r : ℕ∞)) :
    word T (fun i ↦ analyticOrderNatAt (φ i) 0) ≠ 1 := by
  intro he
  exact h.infinite_of_local_orders ha hb (he.symm ▸ IsOfFinOrder.one)

end HasShear

/-- Every finite intrinsic order over the boundary is positive. The support
of the boundary ideal contains the boundary even for a nonclosed set. -/
theorem positive_boundary_order {X Y : Scheme.{0}} {μ : X ⟶ Y} {E : Set Y}
    (hr : r ∈ boundaryOrders μ E) : 0 < r := by
  obtain ⟨x, hx, _, he⟩ := hr
  have hp : 0 < ((boundaryIdeal E).comap μ).colength x := by
    rw [colength_pos, mem_support_comap]
    exact subset_closure hx
  rw [he] at hp
  exact_mod_cast hp

end BoundaryDetection

open OrderComparison BoundaryDetection

/-- With a unit comparison factor the geometric pullback forces at least one
active meridian. No branch, multiplicity or positive order has to be chosen. -/
theorem OrderComparison.PullbackDisc.exists_vanishing {X Y : Scheme.{0}} {μ : X ⟶ Y}
    {E : Set Y} {n r : ℕ} {φ : Fin n → ℂ → ℂ} (d : PullbackDisc μ E φ)
    (ha : ∀ i, AnalyticAt ℂ (φ i) 0) (hr : r ∈ boundaryOrders μ E)
    (hs : ((boundaryIdeal E).comap μ).stalk d.x = Ideal.span {d.t} ^ r) (hu : d.u 0 ≠ 0) :
    ∃ i, φ i 0 = 0 := by
  by_contra! hn
  have hp : AnalyticAt ℂ (∏ j, φ j) 0 := Finset.univ.analyticAt_prod fun i _ ↦ ha i
  have hz : analyticOrderAt (∏ j, φ j) 0 = 0 := by
    apply hp.analyticOrderAt_eq_zero.mpr
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn j
  rw [d.order_eq ha hs hu] at hz
  exact (positive_boundary_order hr).ne' (by exact_mod_cast hz)

namespace AnalyticBoundary

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X} {L G : Type} [Group G] {k : L → ℕ}
    {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {M : BoundaryModel (D := D) p a U Y E}

/-- A local shear at a least-order disc supplies the detection step, including
when a vanishing comparison factor accounts for omitted branches. -/
theorem of_pullback_shear (hloc : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
    ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
      (d : PullbackDisc M.μ.hom E P.φ),
      ((boundaryIdeal E).comap M.μ.hom).stalk d.x = Ideal.span {d.t} ^ r ∧
      P.Labels (c := c) T Q ∧ HasShear (localGenerator (T c)) P.φ) :
    AnalyticBoundary M T Q := by
  apply of_pullback
  intro r hr
  obtain ⟨c, P, d, hs, hl, hw⟩ := hloc r hr
  exact ⟨c, P, d, hs, hl, Or.inl (hw.word_ne_one P.analytic (d.order_le P.analytic hs))⟩

/-- A full pullback disc with nonzero positive semidefinite translation blocks.
The block representation need only exist on the subgroup of this chart. -/
theorem of_pullback_posSemidef_blocks {m : Type} [Fintype m] [DecidableEq m]
    (hloc : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
      ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
        (d : PullbackDisc M.μ.hom E P.φ)
        (A : Subgroup.closure (Set.range (T c)) →* Matrix (m ⊕ m) (m ⊕ m) ℝ)
        (B : Fin (k c) → Matrix m m ℝ),
        ((boundaryIdeal E).comap M.μ.hom).stalk d.x = Ideal.span {d.t} ^ r ∧
        P.Labels (c := c) T Q ∧ d.u 0 ≠ 0 ∧
        ∀ i, P.φ i 0 = 0 → A (localGenerator (T c) i) = Matrix.fromBlocks 1 (B i) 0 1 ∧
          (B i).PosSemidef ∧ B i ≠ 0) : AnalyticBoundary M T Q := by
  apply of_pullback_shear
  intro r hr
  obtain ⟨c, P, d, A, B, hs, hl, hu, hB⟩ := hloc r hr
  obtain ⟨i, hi⟩ := d.exists_vanishing P.analytic hr.1 hs hu
  refine ⟨c, P, d, hs, hl, ?_⟩
  exact HasShear.of_posSemidef_blocks A B (fun j hj ↦ (hB j hj).1)
    (fun j hj ↦ (hB j hj).2.1) ⟨i, hi, (hB i hi).2.2⟩

variable {ι : Type} [Fintype ι] {I : ι → M.Z.X.IdealSheafData} {b : ι → ℕ}

/-- In an SNC presentation only one minimal component and a shear on the
corresponding local group are needed. Empty boundary needs no witnesses. -/
theorem of_presentation_shear
    (hs : (M.μ.hom ≫ Y.π).SNC I) (hir : ∀ i, IsIrreducible ((I i).support : Set M.Z.X))
    (hu : ∀ x, M.μ.hom x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (he : (boundaryIdeal E).comap M.μ.hom = ∏ j, I j ^ b j)
    (hloc : Nonempty ι → ∃ i, IsLeast (Set.range b) (b i) ∧
      ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
        (d : PullbackDisc M.μ.hom E P.φ),
        (∀ j, j ≠ i → d.x ∉ (I j).support) ∧ (I i).stalk d.x = Ideal.span {d.t} ∧
        P.Labels (c := c) T Q ∧ HasShear (localGenerator (T c)) P.φ) :
    AnalyticBoundary M T Q := by
  apply of_presentation hs hir hu he
  intro hι
  obtain ⟨i, hi, c, P, d, hx, ht, hl, hw⟩ := hloc hι
  have hb := d.order_le P.analytic (pullback_span he hx ht)
  exact ⟨i, hi, c, P, d, hx, ht, hl, Or.inl (hw.word_ne_one P.analytic hb)⟩

/-- A direct fixed-line criterion for a full set of branches. If each active
meridian shears in the same strict direction, the divisor forces a positive
contribution. No separate vanishing witness or linear functional is required. -/
theorem of_presentation_fixed_line {V : Type} [AddCommGroup V] [Module ℝ V]
    (ρ : G →* Module.End ℝ V)
    (hs : (M.μ.hom ≫ Y.π).SNC I) (hir : ∀ i, IsIrreducible ((I i).support : Set M.Z.X))
    (hu : ∀ x, M.μ.hom x ∈ E ↔ ∃ i, x ∈ (I i).support)
    (he : (boundaryIdeal E).comap M.μ.hom = ∏ j, I j ^ b j)
    (hloc : Nonempty ι → ∃ i, IsLeast (Set.range b) (b i) ∧
      ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c))
        (d : PullbackDisc M.μ.hom E P.φ) (v w : V),
        (∀ j, j ≠ i → d.x ∉ (I j).support) ∧ (I i).stalk d.x = Ideal.span {d.t} ∧
        P.Labels (c := c) T Q ∧ d.u 0 ≠ 0 ∧ w ≠ 0 ∧
        ∀ j, P.φ j 0 = 0 → ρ (T c j) w = w ∧ ∃ t : ℝ, 0 < t ∧ ρ (T c j) v = v + t • w) :
    AnalyticBoundary M T Q := by
  apply of_presentation_shear hs hir hu he
  intro hι
  obtain ⟨i, hi, c, P, d, v, w, hx, ht, hl, hd, hw, hact⟩ := hloc hι
  have hr : b i ∈ boundaryOrders M.μ.hom E := (boundaryOrders_eq_range hs hir hu he).ge hi.1
  obtain ⟨j, hj⟩ := d.exists_vanishing P.analytic hr (pullback_span he hx ht) hd
  have ht' (k : Fin (k c)) (hk : P.φ k 0 = 0) := (hact k hk).2
  choose! t hpos heq using ht'
  refine ⟨i, hi, c, P, d, hx, ht, hl, HasShear.localize ?_⟩
  exact HasShear.of_fixed_line ρ v w t hw (fun k hk ↦ (hact k hk).1) heq
    (fun k hk ↦ (hpos k hk).le) ⟨j, hj, hpos j hj⟩

end AnalyticBoundary

#print axioms BoundaryDetection.shift_word
#print axioms BoundaryDetection.eval_shift_word_pow
#print axioms BoundaryDetection.infinite_of_shear
#print axioms BoundaryDetection.HasShear.of_fixed_line
#print axioms BoundaryDetection.HasShear.of_matrix
#print axioms BoundaryDetection.HasShear.of_posSemidef_blocks
#print axioms BoundaryDetection.HasShear.localize
#print axioms BoundaryDetection.HasShear.infinite_of_support
#print axioms BoundaryDetection.HasShear.infinite_of_orders
#print axioms BoundaryDetection.HasShear.infinite_of_local_orders
#print axioms BoundaryDetection.HasShear.word_ne_one
#print axioms BoundaryDetection.positive_boundary_order
#print axioms OrderComparison.PullbackDisc.exists_vanishing
#print axioms AnalyticBoundary.of_pullback_shear
#print axioms AnalyticBoundary.of_pullback_posSemidef_blocks
#print axioms AnalyticBoundary.of_presentation_shear
#print axioms AnalyticBoundary.of_presentation_fixed_line

end
end Positive

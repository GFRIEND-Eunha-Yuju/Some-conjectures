import Mathlib
import Q473.Rank.Transfer
import Q473.Rank.SplitModel

/-! From the rational image of the limiting endomorphism to the rank-one
obstruction in Section 6. -/

namespace Q473.Limit

open Q473.Rank

variable {σ I N k L : Type} [Fintype σ] [Fintype I] [Fintype N]
    [Field k] [Field L] [Algebra k L]

/-- Combine the output blocks in the extension field, coordinate by coordinate. -/
noncomputable def combineBlocks (β : I → L) : (I × N → k) →ₗ[k] (N → L) where
  toFun x a := ∑ i, β i * algebraMap k L (x (i, a))
  map_add' x y := by
    funext a
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext a
    change (∑ i, β i * algebraMap k L (c * x (i, a))) =
      c • (∑ i, β i * algebraMap k L (x (i, a)))
    rw [Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_left_comm]

theorem combineBlocks_surjective (β : Module.Basis I k L) :
    Function.Surjective (combineBlocks (N := N) (k := k) β) := by
  intro y
  refine ⟨fun p => β.repr (y p.2) p.1, ?_⟩
  funext a
  refine Eq.trans ?_ (β.sum_repr (y a))
  change (∑ i, β i * algebraMap k L (β.repr (y a) i)) =
    ∑ i, β.repr (y a) i • β i
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]

/-- The base-field subspace underlying an extension-field line. -/
noncomputable def restrictedLine (β : Module.Basis I k L) (v : N → L) :
    Submodule k (I × N → k) :=
  ((Submodule.span L ({v} : Set (N → L))).restrictScalars k).comap (combineBlocks β)

theorem image_restrictedLine (β : Module.Basis I k L) (v : N → L) :
    combineBlocks β '' (restrictedLine β v : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * v a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change combineBlocks β x ∈ Submodule.span L ({v} : Set (N → L)) at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := combineBlocks_surjective β (c • v)
    refine ⟨x, ?_, hx⟩
    change combineBlocks β x ∈ Submodule.span L ({v} : Set (N → L))
    exact Submodule.mem_span_singleton.mpr ⟨c, hx.symm⟩

/-- Identifying the rational range suffices to identify the range of the
restricted block action. -/
theorem range_restrictedBlockAction_eq_image (β : I → L)
    (B : I → I → N → N → k) (f : (I × N → k) →ₗ[k] (I × N → k))
    (hf : ∀ x i a, f x (i, a) = ∑ p : I × N, B i p.1 a p.2 * x p)
    (W : Submodule k (I × N → k)) (hrange : LinearMap.range f = W) :
    Set.range (restrictedBlockAction β B) = combineBlocks β '' (W : Set (I × N → k)) := by
  have haction (x : I × N → k) : restrictedBlockAction β B x = combineBlocks β (f x) := by
    funext a
    change (∑ i, β i * algebraMap k L (∑ p : I × N, B i p.1 a p.2 * x p)) =
      ∑ i, β i * algebraMap k L (f x (i, a))
    simp only [hf]
  rw [← hrange]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, ⟨x, rfl⟩, (haction x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, haction x⟩

theorem rankOne_of_range_eq (A : σ → Matrix N N ℤ) (β : I → L)
    (B : I → I → N → N → k)
    (hB : ∀ i j, ∃ x : σ → k, ∀ a b, B i j a b = linComb A x a b)
    (f : (I × N → k) →ₗ[k] (I × N → k))
    (hf : ∀ x i a, f x (i, a) = ∑ p : I × N, B i p.1 a p.2 * x p)
    (W : Submodule k (I × N → k)) (hrange : LinearMap.range f = W)
    (v : N → L) (hv : v ≠ 0)
    (hline : combineBlocks β '' (W : Set (I × N → k)) =
      Set.range (fun c : L => fun a => c * v a)) :
    ∃ y : σ → L, hasRankOne (linComb A y) :=
  line_forces_rankOne A β B hB v hv
    ((range_restrictedBlockAction_eq_image β B f hf W hrange).trans hline)

theorem rankOne_of_range_restrictedLine (A : σ → Matrix N N ℤ) (β : Module.Basis I k L)
    (B : I → I → N → N → k)
    (hB : ∀ i j, ∃ x : σ → k, ∀ a b, B i j a b = linComb A x a b)
    (f : (I × N → k) →ₗ[k] (I × N → k))
    (hf : ∀ x i a, f x (i, a) = ∑ p : I × N, B i p.1 a p.2 * x p)
    (v : N → L) (hv : v ≠ 0) (hrange : LinearMap.range f = restrictedLine β v) :
    ∃ y : σ → L, hasRankOne (linComb A y) :=
  rankOne_of_range_eq A β B hB f hf _ hrange v hv (image_restrictedLine β v)

/-- The characteristic-zero split model rules out the limiting image. -/
theorem range_ne_restrictedLine_of_split_model [DecidableEq N] [CharZero L]
    (A : σ → Matrix N N ℤ)
    (hsplit : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (y : σ → F),
      HasRepeatedBlocks (linComb A y))
    (β : Module.Basis I k L) (B : I → I → N → N → k)
    (hB : ∀ i j, ∃ x : σ → k, ∀ a b, B i j a b = linComb A x a b)
    (f : (I × N → k) →ₗ[k] (I × N → k))
    (hf : ∀ x i a, f x (i, a) = ∑ p : I × N, B i p.1 a p.2 * x p)
    (v : N → L) (hv : v ≠ 0) :
    LinearMap.range f ≠ restrictedLine β v := by
  intro hrange
  obtain ⟨y, hy⟩ := rankOne_of_range_restrictedLine A β B hB f hf v hv hrange
  exact no_rankOne_of_split_model A hsplit L y hy

end Q473.Limit

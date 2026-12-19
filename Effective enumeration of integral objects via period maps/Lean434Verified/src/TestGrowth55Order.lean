import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Finite-dimensional extraction with one-dimensional leading terms.
No section subspace, degree, or ample twist is built into the order. -/
noncomputable section
open Module Function
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (K F G : Type) [Field K] [Field F] [Algebra K F]
  [AddCommGroup G] [LinearOrder G]

/-- Orders are evaluated only on nonzero inputs. The additive order group
can be lexicographically ordered; its zero is not the order of zero. -/
structure FlagOrder where
  ord : F → G
  mul : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  scal : ∀ {c : K}, c ≠ 0 → ord (algebraMap K F c) = 0
  add : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord x < ord y → x+y ≠ 0 ∧ ord (x+y) = ord x
  cancel : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → ord x = ord y →
    ∃ c : K, x - c • y = 0 ∨ ord x < ord (x - c • y)

variable {K F G}
namespace FlagOrder
variable (v : FlagOrder K F G)

theorem one : v.ord 1 = 0 := by simpa using v.scal (one_ne_zero (α := K))

theorem smul {x : F} {c : K} (hc : c ≠ 0) (hx : x ≠ 0) : v.ord (c • x) = v.ord x := by
  rw [Algebra.smul_def, v.mul ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hc) hx,
    v.scal hc, zero_add]

theorem pow {x : F} (hx : x ≠ 0) (k : ℕ) : v.ord (x ^ k) = k • v.ord x := by
  induction k with
  | zero => rw [pow_zero, v.one, zero_smul]
  | succ k ih => rw [pow_succ, v.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

private theorem sum_ne {ι : Type} (x : ι → F) (s : Finset ι)
    (h : ∀ i ∈ s, x i ≠ 0) (hi : ∀ i ∈ s, ∀ j ∈ s, v.ord (x i) = v.ord (x j) → i = j)
    (hs : s.Nonempty) : (∑ i ∈ s, x i) ≠ 0 ∧ ∃ j ∈ s, v.ord (∑ i ∈ s, x i) = v.ord (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hnot ih =>
    have h0 := h i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp [h0]
    have sub : ∀ j ∈ s, j ∈ insert i s := fun j hj ↦ Finset.mem_insert_of_mem hj
    obtain ⟨hn,j,hj,he⟩ := ih (fun j hj ↦ h j (sub j hj))
      (fun j hj k hk ↦ hi j (sub j hj) k (sub k hk)) hne
    have ne : v.ord (x i) ≠ v.ord (∑ a ∈ s, x a) := by
      intro eq
      exact hnot ((hi i (by simp) j (sub j hj) (eq.trans he)).symm ▸ hj)
    rcases ne.lt_or_gt with lt|lt
    · exact ⟨(v.add h0 hn lt).1,i,by simp,(v.add h0 hn lt).2⟩
    rw [add_comm]
    exact ⟨(v.add hn h0 lt).1,j,sub j hj,(v.add hn h0 lt).2.trans he⟩

theorem independent {ι : Type} {x : ι → F} (h : ∀ i, x i ≠ 0)
    (hi : Injective fun i ↦ v.ord (x i)) : LinearIndependent K x := by
  classical
  rw [linearIndependent_iff']
  intro s c he i his
  by_contra hc
  let t := s.filter (fun j ↦ c j ≠ 0)
  have hh (j) (hj : j ∈ t) : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  apply (v.sum_ne (fun j ↦ c j • x j) t (fun j hj ↦ smul_ne_zero (hh j hj) (h j))
    (fun j hj k hk eq ↦ hi (by rw [v.smul (hh j hj) (h j), v.smul (hh k hk) (h k)] at eq; exact eq))
    ⟨i,Finset.mem_filter.mpr ⟨his,hc⟩⟩).1
  apply Eq.trans _ he
  exact Finset.sum_subset (Finset.filter_subset ..) (by
    intro j hj hjt
    have : c j = 0 := by simpa [t,hj] using hjt
    rw [this,zero_smul])

end FlagOrder
end Positive.Active.Deng.Growth55

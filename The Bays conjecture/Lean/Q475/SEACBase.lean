import Q475.StrongBase
import Q475.SEACRank
import Q475.RotundBase

noncomputable section
open scoped Classical
namespace Q475
variable {n : ℕ}

def KummerGeneric (V : Set (Point n)) : Prop :=
  ∀ m : ℕ, 0 < m → Irred {p : Point n |
    ((fun i => (m : ℂ) * p.1 i), (fun i => p.2 i ^ m)) ∈ V}

structure PerfectRotund (V : Set (Point n)) : Prop where
  toric : Toric V
  closed : TorusClosed V
  irred : Irred V
  addFree : AddFree V
  multFree : MultFree V
  rotund : Rotund V
  dim : DimLE V n
  strict : StrictRotund V
  kummer : KummerGeneric V

def DefinedOverBase (V : Set (Point n)) (s : Finset ℂ) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ),
    (∀ p : Point n, p ∈ V ↔ (∀ i, p.2 i ≠ 0) ∧ ∀ P ∈ F, evalPoint p P = 0) ∧
    ∀ P ∈ F, ∀ u ∈ P.support, P.coeff u ∈ graphField s

theorem strong_extension_for (hSC : Schanuel) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG)
    (V : Set (Point n)) (hc : TorusClosed V) (extra : Finset ℂ) :
    ∃ s : Finset ℂ, Γ ≤ rationalSpan s ∧ extra ⊆ s ∧ StrongBase s ∧ DefinedOverBase V s := by
  obtain ⟨F, hF⟩ := hc
  let params := F.biUnion fun P => P.support.image (fun u => P.coeff u)
  obtain ⟨s, hs, hp, hstr⟩ := strong_extension hSC Γ hΓ (extra ∪ params)
  refine ⟨s, hs, Finset.subset_union_left.trans hp, hstr, F, hF, ?_⟩
  intro P hP u hu
  apply IntermediateField.subset_adjoin
  left
  exact hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨P, hP, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩))

def DenseDependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hv : graph x ∈ V, ¬ FullRankOver Γ x ∧ f ⟨graph x, hv⟩ ≠ 0

def DenseIndependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hv : graph x ∈ V, FullRankOver Γ x ∧ f ⟨graph x, hv⟩ ≠ 0

def SEAC : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (Γ : Submodule ℚ ℂ), Γ.FG →
    ∀ V : Set (Point n), PerfectRotund V →
      ∃ x : Fin n → ℂ, graph x ∈ V ∧ FullRankOver Γ x

theorem independent_dense_of_not_dependent (V : Set (Point n)) (Γ : Submodule ℚ ℂ)
    (hi : Irred V) (hd : DenseGraph V ⊤) (h : ¬ DenseDependent V Γ) :
    DenseIndependent V Γ := by
  classical
  intro f hf hf0
  by_contra hfail
  apply h
  intro g hg hg0
  obtain ⟨x, _, hv, hx⟩ :=
    hd (f * g) (mul_mem hf hg) (hi.2 f g hf hg hf0 hg0)
  refine ⟨x, hv, ?_, right_ne_zero_of_mul hx⟩
  exact fun hr => hfail ⟨x, hv, hr, left_ne_zero_of_mul hx⟩

end Q475

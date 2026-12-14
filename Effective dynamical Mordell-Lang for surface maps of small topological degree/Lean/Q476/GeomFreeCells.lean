import Mathlib
import Q476.GeomBlocks
import Q476.GeomFree
import Q476.GeomFreeIndependent

/-!
# The free-coordinate bound for cells in the unmarked function field

Specializing all three markers to one preserves a linear dependence on
earlier monomials of the same degree. Thus a standard exponent in the
function field remains standard after multiplication by the markers.
-/

namespace Q476.GeomFreeCells

open MvPolynomial GeomCells GeomPivotBasis

variable {K E σ Γ : Type*} [Field K] [Field E] [Algebra K E]

theorem standard_marked (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E)
    (deg : (σ →₀ ℕ) → Γ) (d : σ →₀ ℕ)
    (h : standard K m.toSyn deg (fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) d) :
    standard K m.toSyn deg
      (fun v : σ →₀ ℕ => v.prod fun i n => (C (f i) * X (block i)) ^ n) d := by
  let φ := (aeval (fun _ : Fin 3 => (1 : E)) :
    MvPolynomial (Fin 3) E →ₐ[E] E).toLinearMap.restrictScalars K
  have heval (v : σ →₀ ℕ) :
      φ (v.prod fun i n => (C (f i) * X (block i)) ^ n) =
        v.prod fun i n => f i ^ n := by
    change (aeval (fun _ : Fin 3 => (1 : E)) : MvPolynomial (Fin 3) E →ₐ[E] E)
      (v.prod fun i n => (C (f i) * X (block i)) ^ n) = _
    simp [Finsupp.prod]
  intro hmem
  have hle :
      Submodule.span K ((fun v : σ →₀ ℕ => v.prod fun i n =>
        (C (f i) * X (block i)) ^ n) '' {a | deg a = deg d ∧ m.toSyn a < m.toSyn d}) ≤
      (Submodule.span K ((fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) ''
        {a | deg a = deg d ∧ m.toSyn a < m.toSyn d})).comap φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    apply Submodule.mem_comap.mpr
    exact Submodule.subset_span ⟨a, ha, (heval a).symm⟩
  have hφ := Submodule.mem_comap.mp (hle hmem)
  change φ (d.prod fun i n => (C (f i) * X (block i)) ^ n) ∈ _ at hφ
  rw [heval d] at hφ
  exact h hφ

variable [Fintype σ]

theorem free_card_le_five_of_degree (hE : Algebra.trdeg K E = 2)
    (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E)
    (deg : (σ →₀ ℕ) → Γ)
    (hdeg : ∀ a b : σ →₀ ℕ, a.mapDomain block = b.mapDomain block → deg a = deg b)
    (A : Finset (σ → ℕ))
    (hA : ∀ d, standard K m.toSyn deg (fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) d ↔
      Standard A d)
    (M : ℕ) (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) :
    Fintype.card (Free c.val) ≤ 5 := by
  refine GeomFree.standard_card_le_five hE block f
    (standard K m.toSyn deg
      (fun v : σ →₀ ℕ => v.prod fun i n => (C (f i) * X (block i)) ^ n))
    (Function.Embedding.subtype (fun i => (c.val i).val = M)) ?_
    (GeomFreeIndependent.indep_marked_of_degree K m block f deg hdeg).linearIndependent
  intro d
  exact standard_marked m block f deg _ ((hA _).mpr (standard_embDomain A M hM c d))

theorem free_card_le_five (hE : Algebra.trdeg K E = 2)
    (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E) (A : Finset (σ → ℕ))
    (hA : ∀ d, standard K m.toSyn (fun v : σ →₀ ℕ => v.mapDomain block)
      (fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) d ↔ Standard A d)
    (M : ℕ) (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) :
    Fintype.card (Free c.val) ≤ 5 :=
  free_card_le_five_of_degree hE m block f (fun v => v.mapDomain block)
    (fun _ _ h => h) A hA M hM c

theorem mapDomain_eq_degree (block : σ → Fin 3) (d : σ →₀ ℕ) (j : Fin 3) :
    d.mapDomain block j = GeomBlocks.degree block d j := by
  classical
  rw [Finsupp.mapDomain_apply,
    Finsupp.sum_fintype d (fun i n => Finsupp.single (block i) n j) (by simp)]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun i => block i = j) _
    (fun i => by simp) (fun i => d i)

theorem free_card_le_five_of_block_degree (hE : Algebra.trdeg K E = 2)
    (m : MonomialOrder σ) (block : σ → Fin 3) (f : σ → E)
    (deg : (σ →₀ ℕ) →+ (Fin 3 → ℕ)) (hdeg : ∀ d, deg d = GeomBlocks.degree block d)
    (A : Finset (σ → ℕ))
    (hA : ∀ d, standard K m.toSyn deg (fun v : σ →₀ ℕ => v.prod fun i n => f i ^ n) d ↔
      Standard A d)
    (M : ℕ) (hM : ∀ a ∈ A, ∀ i, a i ≤ M) (c : Cell A M) :
    Fintype.card (Free c.val) ≤ 5 := by
  refine free_card_le_five_of_degree hE m block f deg ?_ A hA M hM c
  intro a b hab
  rw [hdeg a, hdeg b]
  funext j
  rw [← mapDomain_eq_degree, ← mapDomain_eq_degree, hab]

end Q476.GeomFreeCells

import Q476.GeomLegalChart

/-! Passing the generic-point test from the affine chart of the surface
to the common unit chart for three iterates. -/

namespace Q476.GeomGenericSource

open Algo GeomLegalGraph GeomLegalChart MvPolynomial
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [Field E] [Algebra L E] {d t : ℕ}

private theorem closed_of_dense {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    (U : Set S) (hd : Dense U) (V : Set Y) (hc : IsClosed V)
    (h : ∀ x : U, x.val.val ∈ V) : S ⊆ V := by
  have sub : U ⊆ (Subtype.val : S → Y) ⁻¹' V := fun x hx => h ⟨x,hx⟩
  have ht : closure U ⊆ (Subtype.val : S → Y) ⁻¹' V :=
    closure_minimal sub (hc.preimage continuous_subtype_val)
  exact fun y hy => ht (hd ⟨y,hy⟩)

theorem unit_form (j₀ : Fin d) (p : MvPolynomial (Fin d) L) :
    ∃ (n : ℕ) (q : MvPolynomial (Fin d) L), q.IsHomogeneous n ∧
      ∀ z : Fin d → L, z j₀ = 1 → eval z q = eval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ a, fun _ _ => rfl⟩
  | add p r hp hr =>
    obtain ⟨n, a, ha, ea⟩ := hp
    obtain ⟨m, b, hb, eb⟩ := hr
    refine ⟨n+m, a * X j₀ ^ m + b * X j₀ ^ n, ?_, ?_⟩
    · exact (ha.mul (isHomogeneous_X_pow j₀ m)).add
        (by simpa only [Nat.add_comm m n] using hb.mul (isHomogeneous_X_pow j₀ n))
    · intro z hz
      simp only [map_add, map_mul, map_pow, eval_X, hz, one_pow, mul_one, ea z hz, eb z hz]
  | mul_X p i hp =>
    obtain ⟨n, a, ha, ea⟩ := hp
    refine ⟨n+1, a * X i, ha.mul (isHomogeneous_X L i), ?_⟩
    intro z hz
    rw [map_mul, map_mul, ea z hz]

variable [DecidableEq L] {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

def Generic (g : ProjectiveLoci charts components) (j₀ : Fin d) (f : Fin d → E) : Prop :=
  ∀ p : MvPolynomial (Fin d) L, aeval f p = 0 ↔
    ∀ z ∈ g.surface, z.val j₀ = 1 → eval z.val p = 0

theorem legal_dense (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsPreirreducible g.surface) (hne : (legal g k).Nonempty) :
    g.surface ⊆ closure (legal g k) := by
  have rel := iteratedDomain_open _ _ _ ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩
    g.maps g.continuous
  obtain ⟨U, hU, eU⟩ := rel k
  obtain ⟨V, hV, eV⟩ := rel (2*k)
  have he : legal g k = g.surface ∩ (U ∩ V) := by
    rw [legal, ← eU, ← eV]
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [he] at hne ⊢
  exact subset_closure_inter_of_isPreirreducible_of_isOpen hirr (hU.inter hV) hne

theorem on_chart (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (hirr : IsPreirreducible g.surface)
    (hne : (chart g k j₀).Nonempty) (hdense : Dense (chart g k j₀))
    (f : Fin d → E) (generic : Generic g j₀ f) (p : MvPolynomial (Fin d) L) :
    aeval f p = 0 ↔ ∀ z : chart g k j₀, eval z.val.val.val p = 0 := by
  rw [generic p]
  constructor
  · intro h z
    exact h z.val.val z.val.property.1.1 (z.property.1 0)
  · intro h z hz hj
    obtain ⟨n, q, hq, eq⟩ := unit_form j₀ p
    have closed : IsClosed {u : NormalPoint L d | eval u.val q = 0} :=
      isClosed_homogeneous_zero hq
    have hlegal : legal g k ⊆ {u : NormalPoint L d | eval u.val q = 0} :=
      closed_of_dense (legal g k) (chart g k j₀) hdense _ closed
        (fun w => (eq w.val.val.val (w.property.1 0)).trans (h w))
    obtain ⟨u, _⟩ := hne
    have hsurface := (legal_dense g k hirr ⟨u.val, u.property⟩).trans
      (closure_minimal hlegal closed)
    exact (eq z.val hj).symm.trans (hsurface hz)

theorem chart_irreducible (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (hirr : IsPreirreducible g.surface) (ho : IsOpen (chart g k j₀)) :
    IsPreirreducible (Set.univ : Set (chart g k j₀)) := by
  have : PreirreducibleSpace (legal g k) :=
    Subtype.preirreducibleSpace (legal_preirreducible g k hirr)
  exact (Subtype.preirreducibleSpace
    (PreirreducibleSpace.isPreirreducible_univ.open_subset ho
      (Set.subset_univ _))).isPreirreducible_univ

end Q476.GeomGenericSource

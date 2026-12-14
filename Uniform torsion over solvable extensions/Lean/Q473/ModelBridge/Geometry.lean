import Q473.ModelBridge.Homology
import Q473.ModelBridge.Stack

/-! A simple factor contributes its division algebra and a rational
homology module free over that algebra. The centre embeds in the algebra.
The split action for a power has matrix entries in the split division
algebra. Stacking, column multiplicities and scalar combinations are
derived from these data. -/

namespace Q473.ModelBridge

open Q473.Rank Q473.PrimeBridge

universe u

/-- The numerical parameters are witnessed by an actual number field,
division algebra and rational homology space. The last condition excludes
all embeddings of fields of the CM degree. -/
inductive SimpleHomology (g t s d : ℕ) : Prop where
  | mk (F D V : Type) [Field F] [NumberField F] [DivisionRing D] [CharZero D]
      [Algebra F D] [FiniteDimensional F D] [AddCommGroup V] [Module ℚ V]
      (hg : 0 < g) (hc : Module.finrank ℚ F = d)
      (hs : Module.finrank F D = s ^ 2) (hv : Module.finrank ℚ V = 2 * g)
      (basis : V ≃ₗ[ℚ] (Fin t → D))
      (noCM : ∀ (E : Type) [Field E] [NumberField E], Module.finrank ℚ E = 2 * g →
        ∀ f : E →+* D, ¬ Function.Injective f)

theorem SimpleHomology.dimensions {g t s d : ℕ} (h : SimpleHomology g t s d) :
    0 < g ∧ t * s ^ 2 * d = 2 * g ∧ d ≠ 2 * g := by
  cases h with
  | mk F D V hg hc hs hv basis noCM =>
    have : Module.Finite ℚ D := Module.Finite.trans F D
    refine ⟨hg, ?_, fun hd => noCM F (hc.trans hd) (algebraMap F D)
      (algebraMap F D).injective⟩
    have hD : Module.finrank ℚ D = d * s ^ 2 := by
      rw [← Module.finrank_mul_finrank ℚ F D, hc, hs]
    have hV : Module.finrank ℚ (Fin t → D) = t * Module.finrank ℚ D := by
      rw [Module.finrank_pi_fintype (R := ℚ) (M := fun _ : Fin t => D)]
      simp
    rw [← hv, basis.finrank_eq, hV, hD]
    ac_rfl

/-- One summand for each simple factor and embedding of its centre.
The action on the entries of a power is ordinary multiplication of
matrices over the split division algebra. -/
def GeometricFactors {N σ : Type} [Fintype N] (A : σ → Matrix N N ℤ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ∃ (B : Type) (_ : Fintype B) (g t s d m : B → ℕ)
      (e : (N → K) ≃ₗ[K]
        (∀ b, Fin (t b) → Fin (m b) → Matrix (Fin (s b)) (Fin (s b)) K))
      (D : σ → ∀ b, Matrix (Fin (m b)) (Fin (m b)) (Matrix (Fin (s b)) (Fin (s b)) K)),
      (∀ b, SimpleHomology (g b) (t b) (s b) (d b)) ∧
      ∀ a (v : N → K) b u i,
        e (((A a).map (fun z => (z : K))).mulVec v) b u i =
          ∑ j, D a b i j * e v b u j

theorem GeometricFactors.regular {N σ : Type} [Fintype N] {A : σ → Matrix N N ℤ}
    (h : GeometricFactors A) : RegularGenerators A := by
  intro K _ _ _
  obtain ⟨B, finB, g, t, s, d, m, e, D, hf, hact⟩ := h K
  refine ⟨B, finB, fun b => Fin (m b) × Fin (s b), fun _ => inferInstance,
    g, d, t, s, e.trans (stackColumns t m s), fun a b => flattenBlocks (D a b),
    fun b => (hf b).dimensions.1, fun b => (hf b).dimensions.2.1,
    fun b => (hf b).dimensions.2.2, ?_⟩
  intro a v b u
  have he : e (((A a).map (fun z => (z : K))).mulVec v) =
      fun c r i => ∑ j, D a c i j * e v c r j := by
    funext c r i
    exact hact a v c r i
  rw [LinearEquiv.trans_apply, he]
  exact stackColumns_mul t m s (D a) (e v) b u

end Q473.ModelBridge

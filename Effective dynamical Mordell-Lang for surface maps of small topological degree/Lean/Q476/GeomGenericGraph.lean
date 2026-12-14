import Q476.GeomGenericLift
import Q476.GeomGenericDegree
import Q476.GeomChartClosed
import Q476.GeomLegalChart

/-! The generic triple gives an injection from the coordinate ring of the
common chart. Its first block alone generates the full function field. -/

namespace Q476.GeomGenericGraph

open Algo GeomLegalGraph GeomLegalChart GeomChartClosed GeomSurfaceCertificate
open scoped Q476.Algo.Zariski

variable {L E : Type*} [Field L] [DecidableEq L] [Field E] [Algebra L E]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

noncomputable def triple (k : ℕ) (f : Fin d → E) (φ : E →ₐ[L] E) :
    (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) → E :=
  GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
    ![f, fun j => (φ ^ k) ((φ ^ k) (f j))] (fun j => (φ ^ k) (f j))

def Generic (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (f : Fin d → E) (φ : E →ₐ[L] E) : Prop :=
  ∀ p : MvPolynomial (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) L,
    MvPolynomial.aeval (triple k f φ) p = 0 ↔
      ∀ z : chart g k j₀, MvPolynomial.eval
        (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
          (ends g k z.val) (middle g k z.val)) p = 0

theorem exists_embedding (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (f : Fin d → E) (φ : E →ₐ[L] E) (h : Generic g k j₀ f φ) :
    ∃ η : ringOfGraph g (Subtype.val : chart g k j₀ → legal g k) →ₐ[L] E,
      Function.Injective η ∧
      (∀ j, η (coord g (Subtype.val : chart g k j₀ → legal g k) (Sum.inl ⟨0,j⟩)) = f j) ∧
      (∀ j, η (coord g (Subtype.val : chart g k j₀ → legal g k) (Sum.inr j)) = (φ ^ k) (f j)) ∧
      ∀ j, η (coord g (Subtype.val : chart g k j₀ → legal g k) (Sum.inl ⟨1,j⟩)) = (φ ^ k) ((φ ^ k) (f j)) := by
  let ι : chart g k j₀ → legal g k := Subtype.val
  obtain ⟨η, hi, hv⟩ := GeomGenericLift.exists_embedding
    (coordinates (ends g k ∘ ι) (middle g k ∘ ι)) (triple k f φ) h
  exact ⟨η, hi, fun j => hv (Sum.inl ⟨0,j⟩), fun j => hv (Sum.inr j),
    fun j => hv (Sum.inl ⟨1,j⟩)⟩

theorem trdeg_two (g : ProjectiveLoci charts components) (k : ℕ) (j₀ : Fin d)
    (η : ringOfGraph g (Subtype.val : chart g k j₀ → legal g k) →ₐ[L] E)
    (hη : Function.Injective η) (f : Fin d → E)
    (h0 : ∀ j, η (coord g (Subtype.val : chart g k j₀ → legal g k) (Sum.inl ⟨0,j⟩)) = f j)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (hE : Algebra.trdeg L E = 2) :
    Algebra.trdeg L (ringOfGraph g (Subtype.val : chart g k j₀ → legal g k)) = 2 :=
  GeomGenericDegree.trdeg_two η hη f
    (fun j => (AlgHom.mem_range η).mpr ⟨_, h0 j⟩) generates hE

end Q476.GeomGenericGraph


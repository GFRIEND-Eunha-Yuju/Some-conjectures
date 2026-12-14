import Q476.GeomLegalGraph
import Q476.GeomChartPad
import Q476.GeomSelected
import Q476.GeomLegalException

/-! Every polynomial on a common unit chart of the legal orbit graph
has a multihomogeneous representative. The cross equations extend to
the entire legal locus. -/

namespace Q476.GeomChartClosed

open Algo GeomLegalGraph GeomSurfaceCertificate GeomKernelHeight GeomProjection
open scoped Q476.Algo.Zariski

variable {L X E : Type*} [Field L] [DecidableEq L] [TopologicalSpace X]
    {d t : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem closed (g : ProjectiveLoci charts components) (k : ℕ)
    (ι : X → legal g k) (hι : Continuous ι) (j₀ : Fin d)
    (outer : ∀ u i, ends g k (ι u) i j₀ = 1)
    (inner : ∀ u, middle g k (ι u) j₀ = 1)
    (p : MvPolynomial (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) L) :
    IsClosed {u : X | MvPolynomial.eval
      (fun i => coordinates (ends g k ∘ ι) (middle g k ∘ ι) i u) p = 0} := by
  obtain ⟨_, _, q, hq, heq⟩ := GeomChartPad.exists_pad p j₀
  have eq : {u : X | MvPolynomial.eval
      (fun i => coordinates (ends g k ∘ ι) (middle g k ∘ ι) i u) p = 0} =
      ι ⁻¹' {z : legal g k | MvPolynomial.eval
        (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
          (ends g k z) (middle g k z)) q = 0} := by
    ext u
    exact iff_of_eq (congrArg (fun a : L => a = 0)
      (heq (ends g k (ι u)) (middle g k (ι u)) (outer u) (inner u)))
  rw [eq]
  exact (closed_equation g k q hq).preimage hι

noncomputable abbrev ringOfGraph (g : ProjectiveLoci charts components) {k : ℕ}
    (ι : X → legal g k) :=
  GeomChartField.B (coordinates (ends g k ∘ ι) (middle g k ∘ ι))

def coord (g : ProjectiveLoci charts components) {k : ℕ} (ι : X → legal g k)
    (i : Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) : ringOfGraph g ι :=
  GeomChartField.coord (coordinates (ends g k ∘ ι) (middle g k ∘ ι)) i

theorem certificate_at_step [Nonempty X] [Field E] [Algebra L E]
    (g : ProjectiveLoci charts components) (s : DegreeInput) (hJ : s.J = d)
    (ι : X → legal g s.step.val) (hι : Continuous ι) (dense : DenseRange ι)
    (j₀ : Fin d) (outer : ∀ u i, ends g s.step.val (ι u) i j₀ = 1)
    (inner : ∀ u, middle g s.step.val (ι u) j₀ = 1)
    (order : MonomialOrder (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d))
    (irreducible : IsPreirreducible (Set.univ : Set X))
    (surface : Algebra.trdeg L (ringOfGraph g ι) = 2)
    (η : ringOfGraph g ι →ₐ[L] E) (hη : Function.Injective η)
    (φ : E →ₐ[L] E) (f : Fin d → E)
    (h0 : ∀ j, η (coord g ι (Sum.inl ⟨0,j⟩)) = f j)
    (h1 : ∀ j, η (coord g ι (Sum.inr j)) = (φ ^ s.step.val) (f j))
    (h2 : ∀ j, η (coord g ι (Sum.inl ⟨1,j⟩)) = (φ ^ s.step.val) ((φ ^ s.step.val) (f j)))
    (A : Submodule L E) (hA : A = Submodule.span L (Set.range f))
    (generates : functionField A = ⊤) (degrees : GeomSelected.DegreeData s A φ)
    (b : ℕ) (associated : b = s.δ ^ s.step.val) :
    ∃ (m : ℕ) (P : GeomArithmeticBridge.Vector L d 2),
      0 < m ∧
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b, 1]) ∧
      (∃ z : legal g s.step.val,
        vector P (ends g s.step.val z) (middle g s.step.val z) j₀ ≠ 0) ∧
      ∀ z : legal g s.step.val, ∀ i j,
        vector P (ends g s.step.val z) (middle g s.step.val z) i *
          middle g s.step.val z j ^ (m * (4*b+2+1)) =
        vector P (ends g s.step.val z) (middle g s.step.val z) j *
          middle g s.step.val z i ^ (m * (4*b+2+1)) := by
  have hone : (1 : E) ∈ A := by
    have e : coord g ι (Sum.inl ⟨0,j₀⟩) = 1 :=
      Subtype.ext (funext fun u => outer u 0)
    have p : f j₀ = 1 := (h0 j₀).symm.trans ((congrArg η e).trans (map_one η))
    rw [hA]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨j₀,p⟩)
  obtain ⟨m, P, hm, hP, ⟨u, hu⟩, cross⟩ :=
    GeomSelected.geometric_certificate_at_step s (by simpa only [Fintype.card_fin] using hJ)
      ι (ends g s.step.val) (middle g s.step.val) j₀
      (fun u => by rw [inner]; exact one_ne_zero) order irreducible
      (closed g s.step.val ι hι j₀ outer inner) surface (ringOfGraph g ι) (coord g ι)
      (fun _ => rfl) η hη φ f h0 h1 h2 A hA hone generates degrees b associated
      (fun _ p hp => closed_equation g s.step.val p hp)
  exact ⟨m, P, hm, hP, ⟨ι u, hu⟩, fun z => cross z (dense z)⟩

end Q476.GeomChartClosed

import Q476.GeomPairDegrees
import Q476.GeomPositiveSlope
import Q476.GeomInverse

/-!
# Q476. Construct an inverse-graph component from a chart

The underlying point set, topology, chart and both coordinate maps are
preserved by definition. The two degrees are selected from the chart's
bigraded Hilbert formula and its projection bounds.
-/

namespace Q476.GeomBuildInverse

open GeomPairDegrees GeomPairSlope GeomProjection
open scoped Pointwise

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

noncomputable def build (d Δ b : ℕ) {Z X : Type*} [topology : TopologicalSpace Z]
    (chart : X → Z) (x y : Z → Fin d → K)
    (pivotIndex : Fin d) (pivot : ∀ u, y (chart u) pivotIndex ≠ 0)
    (dense : DenseRange chart)
    (hx : ∀ z, x z ≠ 0) (hy : ∀ z, y z ≠ 0)
    (distinct : ∀ z w : Z, w ≠ z →
      (∃ i j, x z i * x w j ≠ x z j * x w i) ∨
      (∃ i j, y z i * y w j ≠ y z j * y w i))
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => Fin d) ⊕ Fin d) K,
      ∀ i j : ℕ, GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) r ![i] j →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x z] (y z)) r = 0})
    (m : MonomialOrder (Sigma (GeomGraphLinear.PadIndex (Fin d)) ⊕ Fin d))
    (R : Subalgebra K (X → K))
    (hxR : ∀ i, (fun u => x (chart u) i) ∈ R)
    (hyR : ∀ j, (fun u => y (chart u) j) ∈ R)
    (η : R →ₐ[K] E) (hη : Function.Injective η) (hE : Algebra.trdeg K E = 1)
    (U V : Submodule K E)
    (hU : U = Submodule.span K (Set.range fun i => η ⟨fun u => x (chart u) i, hxR i⟩))
    (hV : V = Submodule.span K (Set.range fun j => η ⟨fun u => y (chart u) j, hyR j⟩))
    (h1U : (1 : E) ∈ U) (h1V : (1 : E) ∈ V)
    (gen : functionField U = ⊤)
    (first : ∃ s : ℝ, 0 < s ∧ HasSlope (fun n : ℕ => Module.finrank K ↥(U ^ n)) s)
    (second : ImageBound V Δ (b ^ GeomReturnGraph.length d Δ)) :
    GeomInverse.Component d Δ b K :=
  let degrees := pair_degrees (fun u => ![x (chart u)]) (y ∘ chart)
    m R hxR hyR η hη hE U V hU hV Δ (b ^ GeomReturnGraph.length d Δ)
    h1U h1V gen first second
  let bounds := degrees.choose_spec.choose_spec
  { Z := Z
    topology := topology
    X := X
    chart := chart
    x := x
    y := y
    pivotIndex := pivotIndex
    pivot := pivot
    dense := dense
    hx := hx
    hy := hy
    distinct := distinct
    irreducible := irreducible
    closed := closed
    first := degrees.choose
    second := degrees.choose_spec.choose
    first_positive := bounds.1
    second_bound := bounds.2.1
    hilbert := bounds.2.2 }

/-- The first projected degree follows from the transcendence degree
and generation by the first coordinates. -/
noncomputable def build_of_trdeg (d Δ b : ℕ) {Z X : Type*} [topology : TopologicalSpace Z]
    (chart : X → Z) (x y : Z → Fin d → K)
    (pivotIndex : Fin d) (pivot : ∀ u, y (chart u) pivotIndex ≠ 0)
    (dense : DenseRange chart)
    (hx : ∀ z, x z ≠ 0) (hy : ∀ z, y z ≠ 0)
    (distinct : ∀ z w : Z, w ≠ z →
      (∃ i j, x z i * x w j ≠ x z j * x w i) ∨
      (∃ i j, y z i * y w j ≠ y z j * y w i))
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closed : ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => Fin d) ⊕ Fin d) K,
      ∀ i j : ℕ, GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) r ![i] j →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x z] (y z)) r = 0})
    (m : MonomialOrder (Sigma (GeomGraphLinear.PadIndex (Fin d)) ⊕ Fin d))
    (R : Subalgebra K (X → K))
    (hxR : ∀ i, (fun u => x (chart u) i) ∈ R)
    (hyR : ∀ j, (fun u => y (chart u) j) ∈ R)
    (η : R →ₐ[K] E) (hη : Function.Injective η) (hE : Algebra.trdeg K E = 1)
    (U V : Submodule K E)
    (hU : U = Submodule.span K (Set.range fun i => η ⟨fun u => x (chart u) i, hxR i⟩))
    (hV : V = Submodule.span K (Set.range fun j => η ⟨fun u => y (chart u) j, hyR j⟩))
    (h1U : (1 : E) ∈ U) (h1V : (1 : E) ∈ V)
    (gen : functionField U = ⊤)
    (second : ImageBound V Δ (b ^ GeomReturnGraph.length d Δ)) :
    GeomInverse.Component d Δ b K :=
  build d Δ b chart x y pivotIndex pivot dense hx hy distinct irreducible closed
    m R hxR hyR η hη hE U V hU hV h1U h1V gen
    (GeomPositiveSlope.first_slope (fun u => ![x (chart u)]) m R hxR η hη hE U hU h1U gen)
    second

end Q476.GeomBuildInverse

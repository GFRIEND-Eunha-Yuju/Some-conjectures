import Q476.GeomPossible

namespace Q476.GenericQuadratic
open GeomGraphHilbert GeomHilbertCells GeomRankLimit GeomSurfaceCertificate
open scoped Pointwise

variable {L E T : Type*} [Field L] [Field E] [Algebra L E] {d : ℕ}

def PolynomialLaw (H : ℕ → ℕ → ℕ) : Prop :=
  ∃ a b c u v w : ℝ, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
    (H i j : ℝ) = a * (i : ℝ)^2 + b * (j : ℝ)^2 + c * i * j + u * i + v * j + w

theorem slice (H : ℕ → ℕ → ℕ) (poly : EventuallyQuadratic (fun n => H (n 0) (n 1))) :
    PolynomialLaw H := by
  obtain ⟨Q,⟨a,b,c,p,q,r,e⟩,u,v,w,t,N,h⟩ := poly
  refine ⟨a,b,p,u + q * N,v + r * N,c * (N : ℝ)^2 + w*N + t,N,?_⟩
  intro i j hi hj
  have z := h ![i,j,N] (by intro k; fin_cases k; exact hi; exact hj; exact le_rfl)
  change (H i j : ℝ) = Q i j N + u * i + v * j + w * N + t at z
  rw [z,e]
  ring

set_option maxHeartbeats 600000 in
theorem polynomial (B : Subalgebra L (T → L)) (a b : Fin d → B)
    (η : B →ₐ[L] E) (inj : Function.Injective η) (dim : Algebra.trdeg L E = 2)
    (j : Fin d) :
    PolynomialLaw (fun m n : ℕ => Module.finrank L
      ↥((Submodule.span L (Set.range (fun i => η (a i)))) ^ m *
        (Submodule.span L (Set.range (fun i => η (b i)))) ^ n)) := by
  let x : T → Fin 2 → Fin d → L := fun z => ![fun i => (a i).val z, fun _ => 1]
  let y : T → Fin d → L := fun z i => (b i).val z
  let v : Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d → B :=
    Sum.elim (fun i => (![a,fun _ => 1] : Fin 2 → Fin d → B) i.1 i.2) b
  have hv (i) : (v i : T → L) =
      fun z => GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) (x z) (y z) i := by
    rcases i with ⟨i,s⟩ | s
    · fin_cases i <;> rfl
    · rfl
  have he := eventually_quadratic (D := fun _ : Fin 2 => Fin d) x y
    (GeomPossible.monomialOrder _) B v hv η inj dim
  have : Nonempty (Fin d) := ⟨j⟩
  have hor : Submodule.span L (Set.range (fun i : Fin d => η (v (Sum.inl ⟨1,i⟩)))) = 1 := by
    change Submodule.span L (Set.range (fun _ : Fin d => η 1)) = 1
    rw [map_one, Set.range_const, Submodule.one_eq_span]
  apply slice
  convert he using 1
  funext n
  rw [GeomChartRank.hilbert_eq_finrank_ranges (D := fun _ : Fin 2 => Fin d)
    x y B v hv η inj n, hor, one_pow, mul_one]
  <;> rfl

end Q476.GenericQuadratic


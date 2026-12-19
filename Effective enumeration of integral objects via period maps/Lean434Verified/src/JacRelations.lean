import JacLocal
import JacDifferential

namespace Bridge434.Jac

open KaehlerDifferential MvPolynomial

variable {k : Type} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    {σ ι : Type*} {n : ℕ} (b : Module.Basis (Fin n) A Ω[A⁄k]) (t : σ → A)

theorem coordinate_minor_one (a : Fin n → σ)
    (hb : ∀ j, b j = KaehlerDifferential.D k A (t (a j))) :
    (diffCoords b t).submatrix a id = 1 := by
  ext i j
  change b.repr (KaehlerDifferential.D k A (t (a i))) j = _
  rw [← hb, b.repr_self, Finsupp.single_apply, Matrix.one_apply]

theorem coordinate_row_zero (i : σ) (hi : t i = 1) :
    diffCoords b t i = 0 := by
  funext j
  change b.repr (KaehlerDifferential.D k A (t i)) j = 0
  simp [hi]

theorem gradient_times_coordinates [Fintype σ] (g : ι → MvPolynomial σ k)
    (hg : ∀ i, aeval t (g i) = 0) :
    (Matrix.of fun i j => aeval t (pderiv j (g i))) * diffCoords b t = 0 := by
  ext i j
  have hr := congrArg (b.coord j) (kaehler_relation t (g i) (hg i))
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hr
  exact hr

theorem coordinate_frame_injective {L : Type*} [Field L] (φ : A →+* L)
    (a : Fin n → σ) (hb : ∀ j, b j = KaehlerDifferential.D k A (t (a j))) :
    Function.Injective ((diffCoords b t).map φ).mulVec := by
  have he : ((diffCoords b t).map φ).submatrix a id = 1 := by
    ext i j
    change φ ((diffCoords b t).submatrix a id i j) = _
    rw [coordinate_minor_one b t a hb]
    simp [Matrix.one_apply]
  intro u v h
  have h' : (((diffCoords b t).map φ).submatrix a id).mulVec u =
      (((diffCoords b t).map φ).submatrix a id).mulVec v :=
    funext fun i => congrFun h (a i)
  rwa [he, Matrix.one_mulVec, Matrix.one_mulVec] at h'

end Bridge434.Jac

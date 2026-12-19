import JacCompare
import JacAccept

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry MvPolynomial

namespace Bridge434.Jac

variable {k K : Type} [Field k] [Field K] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {r : Type*} [Fintype r] [DecidableEq r] {n m : ℕ}

/-- The two guard obligations for one block of gradient rows. A nonzero
minor forces acceptance. Every accepted block evaluates to the same raw
volume tuple up to one unit, even when no minor was specified beforehand. -/
theorem positive_block (h : SmoothN π n) (x : X) (φ : X.Os x →+* K)
    (s t : r ⊕ Fin n → X.Raw) (i : r ⊕ Fin n) (b : Fin n → r ⊕ Fin n)
    (hi : IsUnit (s i x)) (ht : t i x = 1) (hs : ∀ j, s j x = s i x * t j x)
    (hz : π.Chart x (fun j => t (b j) x))
    (e : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (g : r → MvPolynomial (r ⊕ Fin n) k) :
    letI := (π.spOs x).toAlgebra
    let z := fun j => t j x
    let G := (Matrix.of fun l j => aeval z (pderiv j (g l))).map φ
    let out := fun j => (stack G (pairRows (φ ∘ z) (e j))).det
    (∀ l, aeval z (g l) = 0) →
    ((∃ a : r → r ⊕ Fin n, (G.submatrix id a).det ≠ 0) → ∃ j, out j ≠ 0) ∧
    ((∃ j, out j ≠ 0) → ∃ c : K, c ≠ 0 ∧
      ∀ j, out j = c * φ (rawVolume h s (e j) x)) := by
  letI := (π.spOs x).toAlgebra
  intro z G out hg
  obtain ⟨B, hB, hu, hv⟩ := rawVolume_local h hz s t i hs
  constructor
  · intro hm
    have hd := coordinate_frame_injective B z φ b hB
    have hzero : G * (diffCoords B z).map φ = 0 := by
      unfold G
      rw [← eval_rect_mul, gradient_times_coordinates B z g hg]
      ext l j
      exact map_zero φ
    have ha : (diffCoords B z).map φ i = 0 := by
      funext j
      change φ (diffCoords B z i j) = 0
      rw [coordinate_row_zero B z i ht]
      exact map_zero φ
    have hx : (φ ∘ z) i = 1 := (congrArg φ ht).trans (map_one φ)
    obtain ⟨a, ha'⟩ := accepted_twists G _ hd hzero hm (φ ∘ z) i hx ha
    refine ⟨e.symm (fun j => (i, a j)), ?_⟩
    unfold out
    rw [e.apply_symm_apply]
    exact ha'
  · intro hne
    exact compare_stalk_outputs φ B z b hB g hg _ ((hi.pow (2 * n)).mul hu)
      e (fun j => rawVolume h s (e j) x) (fun j => hv (e j)) G rfl hne

end Bridge434.Jac

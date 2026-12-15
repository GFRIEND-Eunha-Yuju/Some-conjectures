import JacTwist
import JacRaw
import JacVolume

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Bridge434.Jac

noncomputable section

open KaehlerDifferential

variable {σ : Type*} [DecidableEq σ] {n : ℕ} {k : Type} [Field k]

section Coordinates

variable {A : Type*} [CommRing A] [Algebra k A]

def pairRows (t : σ → A) (I : Fin n → σ × σ) : Matrix (Fin n) σ A :=
  Matrix.of fun j => twistRow t (I j).1 (I j).2

def diffCoords (b : Module.Basis (Fin n) A Ω[A⁄k]) (t : σ → A) :
    Matrix σ (Fin n) A :=
  Matrix.of fun j l => b.repr (KaehlerDifferential.D k A (t j)) l

theorem det_pairRows_diffCoords [Fintype σ] (b : Module.Basis (Fin n) A Ω[A⁄k])
    (t : σ → A) (I : Fin n → σ × σ) :
    b.det (fun j => t (I j).1 • KaehlerDifferential.D k A (t (I j).2) -
      t (I j).2 • KaehlerDifferential.D k A (t (I j).1)) =
      (pairRows t I * diffCoords b t).det := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext j l
  have row : Matrix.vecMul (twistRow t (I j).1 (I j).2) (diffCoords b t) =
      t (I j).1 • diffCoords b t (I j).2 - t (I j).2 • diffCoords b t (I j).1 := by
    rw [twistRow, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul,
      Matrix.single_one_vecMul, Matrix.single_one_vecMul]
    rfl
  refine Eq.trans ?_ (congrFun row l).symm
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply, map_sub, map_smul,
    Finsupp.sub_apply, Finsupp.smul_apply, Pi.sub_apply, Pi.smul_apply,
    diffCoords, Matrix.of_apply]

end Coordinates

variable {X : Scheme.{0}} {π : X ⟶ Sp k} {x : X} {z : Fin n → X.Os x}

/-- All ordered tuples of pairs use the same coordinate basis and volume unit. -/
theorem rawVolume_local [Fintype σ] (h : SmoothN π n) (hz : π.Chart x z)
    (s t : σ → X.Raw) (i : σ) (hs : ∀ j, s j x = s i x * t j x) :
    letI := (π.spOs x).toAlgebra
    ∃ b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k],
      (∀ j, b j = KaehlerDifferential.D k (X.Os x) (z j)) ∧
      IsUnit (h.volume x z) ∧ ∀ I : Fin n → σ × σ,
      rawVolume h s I x = (s i x)^(2 * n) * h.volume x z *
        (pairRows (fun j => t j x) I * diffCoords b (fun j => t j x)).det := by
  letI := (π.spOs x).toAlgebra
  obtain ⟨b, u, hb, hu, hc, hv⟩ := volume_det_chart h hz
  refine ⟨b, hb, hc, fun I => ?_⟩
  rw [rawVolume_scale h s t i I x hs, mul_assoc, ← det_pairRows_diffCoords, ← hv]
  apply congrArg ((s i x)^(2 * n) * ·)
  unfold rawVolume
  apply congrArg (h.cot.volume x)
  funext j
  simp only [Function.comp_apply, rawOmega, map_sub, map_smul, hu]

end

end Bridge434.Jac

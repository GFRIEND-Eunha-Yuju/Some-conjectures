import OAI.NumberTheory.EffectiveVojta.PatchGraphEquations
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens

/-! A graph certificate over a finitely presented ring specializes to an
actual lift over the same field as the input point. The outside equation is
verified by supplying its multiplicative inverse modulo the relations. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open MvPolynomial

namespace Q474.Geometry

variable {X Y : Scheme.{0}} {K F A : Type} [Field K] [Field F] [Algebra K F]
    [CommRing A] [Algebra K A] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {α : K} {E : List Poly}

theorem graph_specialization (hf : f ≫ π = ρ) (h : GraphEqs P Q f α E)
    (cut : Poly) (I : Ideal A) (u : Fin P.n → A) (v : Fin Q.n → A)
    (inverse : A)
    (he : ∀ p ∈ E, aeval (Fin.append u v) (p.val α (P.n + Q.n)) ∈ I)
    (hi : aeval v (cut.val α Q.n) * inverse - 1 ∈ I)
    (z : A →ₐ[K] F) (hz : I ≤ RingHom.ker z)
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap K F)) (hP : x.support ∈ P.U)
    (hcoord : P.coord x = List.ofFn (fun j => z (u j))) :
    ∃ y : Y.pt F, f.pt y = x ∧ y.support ∈ Q.outside α cut := by
  have hzero : ∀ p ∈ E, p.eval (algebraMap K F α)
      (P.coord x ++ List.ofFn (fun j => z (v j))) = 0 := by
    intro p hp
    have hcomp : Fin.append (fun j => z (u j)) (fun j => z (v j)) =
        fun j => z (Fin.append u v j) := by
      funext j
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left]
      | right j => rw [Fin.append_right, Fin.append_right]
    rw [hcoord, ← List.ofFn_fin_append, hcomp, Poly.eval_ofFn, ← comp_aeval_apply]
    exact RingHom.mem_ker.mp (hz (he p hp))
  obtain ⟨y, hy, hxy, hv⟩ :=
    (h x hx hP (List.ofFn (fun j => z (v j))) List.length_ofFn).mp hzero
  have hρ : ρ.pt y = Sp.pt (algebraMap K F) := by
    rw [← hf, Scheme.pt.pt_comp, hxy, hx]
  refine ⟨y, hxy, (Q.mem_outside _ _ hρ).mpr ⟨hy, ?_⟩⟩
  rw [hv, Poly.eval_ofFn, ← comp_aeval_apply]
  have hunit := RingHom.mem_ker.mp (hz hi)
  rw [map_sub, map_one, map_mul, sub_eq_zero] at hunit
  exact left_ne_zero_of_mul_eq_one hunit

theorem graph_generic_data (hf : f ≫ π = ρ) (h : GraphEqs P Q f α E)
    (cut : Poly) (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap K F))
    (hP : x.support ∈ P.U) (y : Y.pt F) (hxy : f.pt y = x)
    (hy : y.support ∈ Q.outside α cut) :
    ∃ v : Fin Q.n → F, ∃ inverse : F,
      (∀ p ∈ E, aeval (Fin.append (P.ev x) v) (p.val α (P.n + Q.n)) = 0) ∧
      aeval v (cut.val α Q.n) * inverse = 1 := by
  have hρ : ρ.pt y = Sp.pt (algebraMap K F) := by
    rw [← hf, Scheme.pt.pt_comp, hxy, hx]
  obtain ⟨hQ, hcut⟩ := (Q.mem_outside _ _ hρ).mp hy
  refine ⟨Q.ev y, (aeval (Q.ev y) (cut.val α Q.n))⁻¹, ?_, ?_⟩
  · intro p hp
    have hzero := (h x hx hP (Q.coord y) (Q.length_coord y)).mpr ⟨y, hQ, hxy, rfl⟩ p hp
    unfold Patch.coord at hzero
    rwa [← List.ofFn_fin_append, Poly.eval_ofFn] at hzero
  · apply mul_inv_cancel₀
    rwa [Patch.coord, Poly.eval_ofFn] at hcut

end Q474.Geometry

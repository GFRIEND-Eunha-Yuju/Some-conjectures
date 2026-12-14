import Q476.GeomLegalDetection
import Q476.GeomGaloisProjection
import Q476.GeomGaloisPaths

namespace Q476.GeomGaloisTriple

open Algo GeomLegalGraph GeomKernelHeight GeomCoefficientDescent
open scoped Q476.Algo.Zariski

variable {K L : Type*} [Field K] [Field L] [DecidableEq L] {d t : ℕ}
    {components : Fin t → DNF (Fin d) L}

theorem paths {charts : List (Fin d → PolyExpr (Fin d) L)}
    (g : ProjectiveLoci charts components) (k : ℕ) (z : legal g k) :
    partialIterate (projectiveStep charts) k z.val = some ((definedValue charts)^[k] z.val) ∧
    partialIterate (projectiveStep charts) k ((definedValue charts)^[k] z.val) =
      some ((definedValue charts)^[2*k] z.val) := by
  have valid (n : ℕ)
      (hn : z.val ∈ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) n) :
      partialIterate (projectiveStep charts) n z.val = some ((definedValue charts)^[n] z.val) :=
    (iteratedDomain_graph g.surface (atlasDomain charts) (definedValue charts)
      (projectiveStep charts) (fun x _ y => projectiveStep_graph charts x y)
      g.maps n z.val z.property.1.1 _).mpr ⟨hn,rfl⟩
  have hk := valid k z.property.1.2
  have hl := valid (2*k) z.property.2
  refine ⟨hk, ?_⟩
  rw [two_mul, partialIterate_add, hk] at hl
  rw [two_mul]
  exact hl

variable [Algebra K L] {charts : List (Fin d → PolyExpr (Fin d) K)}

theorem conjugate (g : ProjectiveLoci (charts.map (mapChart (algebraMap K L))) components)
    (S : DNF (Fin d) K)
    (surface : ∀ p, p ∈ g.surface ↔ DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val)
    (k : ℕ) (z : legal g k) (σ : L ≃ₐ[K] L) :
    ∃ w : legal g k, w.val.val = σ ∘ z.val.val ∧
      (∀ i j, ends g k w i j = σ (ends g k z i j)) ∧
      ∀ j, middle g k w j = σ (middle g k z j) := by
  obtain ⟨h₁,h₂⟩ := paths g k z
  have hs : mapNormal σ.toRingEquiv.toRingHom z.val ∈ g.surface :=
    (surface _).mpr ((GeomGaloisPaths.holds σ S _).mpr ((surface z.val).mp z.property.1.1))
  obtain ⟨w,hw,hx,hy⟩ := GeomLegalDetection.realize g k _ _ _ hs
    (GeomGaloisPaths.run σ charts k _ _ h₁) (GeomGaloisPaths.run σ charts k _ _ h₂)
  refine ⟨w, congrArg Subtype.val hw, ?_, fun j => congrFun hy j⟩
  intro i j
  rw [hx]
  fin_cases i <;> rfl

noncomputable def extend (K L : Type*) [Field K] [Field L] [Algebra K L]
    (P : GeomArithmeticBridge.Vector K d 2) : GeomArithmeticBridge.Vector L d 2 :=
  fun j => MvPolynomial.map (algebraMap K L) (P j)

theorem descend [CharZero K] [IsAlgClosure K L]
    (g : ProjectiveLoci (charts.map (mapChart (algebraMap K L))) components)
    (S : DNF (Fin d) K)
    (surface : ∀ p, p ∈ g.surface ↔ DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val)
    (k m b : ℕ) (P : GeomArithmeticBridge.Vector L d 2)
    (degree : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b,1])
    (u : legal g k) (j₀ : Fin d) (hu : vector P (ends g k u) (middle g k u) j₀ ≠ 0)
    (cross : ∀ z : legal g k, ∀ i j,
      vector P (ends g k z) (middle g k z) i * middle g k z j ^ (m * (4*b+2+1)) =
      vector P (ends g k z) (middle g k z) j * middle g k z i ^ (m * (4*b+2+1))) :
    ∃ Q : GeomArithmeticBridge.Vector K d 2,
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (Q j) m ![b,1]) ∧
      vector (extend K L Q) (ends g k u) (middle g k u) j₀ ≠ 0 ∧
      ∀ z : legal g k, ∀ i j,
        vector (extend K L Q) (ends g k z) (middle g k z) i *
          middle g k z j ^ (m * (4*b+2+1)) =
        vector (extend K L Q) (ends g k z) (middle g k z) j *
          middle g k z i ^ (m * (4*b+2+1)) := by
  let points (z : legal g k) :=
    GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) (ends g k z) (middle g k z)
  obtain ⟨T,hT⟩ := LocalCharts.exists_project_outside K
    (RingHom.ker (MvPolynomial.eval (points u))) (P j₀) hu
  refine ⟨fun j => project T (P j), ?_, hT, ?_⟩
  · intro j a ha
    exact degree j a (support_project_subset T (P j) ha)
  intro z
  refine GeomGaloisProjection.cross T P (points z) (middle g k z) (fun _ => rfl)
    (m * (4*b+2+1)) ?_
  intro σ i j
  obtain ⟨w,_,hw,hy⟩ := conjugate g S surface k z σ
  have eq : points w = σ ∘ points z := by
    funext a
    rcases a with ⟨i,j⟩ | j
    · exact hw i j
    · exact hy j
  rw [← eq, ← hy j, ← hy i]
  exact cross w i j

end Q476.GeomGaloisTriple

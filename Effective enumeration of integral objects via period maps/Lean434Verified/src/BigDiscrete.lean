import PositiveBigFromChart
import PeriodDifferential

/-! # Bigness detected by a discrete observation of section ratios

No surjectivity of a derivative and no choice of a maximal minor are input.
The projective linear system may have more coordinates than the dimension.
The construction of its *global regular sections* is a separate issue.
-/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Filter Topology Module
namespace Positive
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Coordinate projection onto a nonsingular minor of an injective linear map. -/
theorem project_minor {n m : ℕ} (h : finrank ℂ E = n)
    (f : E →ₗ[ℂ] (Fin m → ℂ)) (hi : Function.Injective f) :
    ∃ j : Fin n → Fin m, Function.Injective j ∧
      Function.Surjective (fun x i => f x (j i)) := by
  classical
  let p := (Pi.basisFun ℂ (Fin m)).dualBasis
  have hs : Submodule.span ℂ (f.dualMap '' Set.range p) = ⊤ := by
    rw [← Submodule.map_span, p.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.dualMap_surjective_iff.mpr hi
  obtain ⟨s, hsub, hsp, hli⟩ := exists_linearIndependent ℂ (f.dualMap '' Set.range p)
  let b : Basis s ℂ (Dual ℂ E) := Basis.mk hli (by rw [Subtype.range_val, hsp, hs])
  let e : Fin n ≃ s := (finBasisOfFinrankEq ℂ E h).dualBasis.indexEquiv b
  have hchoose (i : Fin n) : ∃ k, f.dualMap (p k) = (e i).val := by
    obtain ⟨_, ⟨k, rfl⟩, heq⟩ := hsub (e i).property
    exact ⟨k, heq⟩
  choose j hj using hchoose
  have hp (i : Fin n) (x : E) : b (e i) x = f x (j i) := by
    rw [show b (e i) = (e i).val by unfold b; rw [Basis.mk_apply]]
    rw [← hj i, LinearMap.dualMap_apply]
    exact ((Pi.basisFun ℂ (Fin m)).dualBasis_apply _ _).trans (Pi.basisFun_repr ..)
  refine ⟨j, ?_, ?_⟩
  · intro i k eq
    apply e.injective
    exact Subtype.ext (by rw [← hj, ← hj, eq])
  let g : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => f.dualMap (p (j i))
  have hg (x : E) (i : Fin n) : g x i = f x (j i) := by
    rw [← hp]
    rw [show b (e i) = (e i).val by unfold b; rw [Basis.mk_apply]]
    change f.dualMap (p (j i)) x = (e i).val x
    rw [hj]
  suffices hi' : Function.Injective g by
    have he : finrank ℂ E = finrank ℂ (Fin n → ℂ) := by rw [finrank_pi, Fintype.card_fin, h]
    intro y
    obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi' y
    exact ⟨x, funext fun i => (hg x i).symm⟩
  intro x y hxy
  have H : Dual.eval ℂ E x = Dual.eval ℂ E y := by
    apply b.ext
    intro a
    obtain ⟨i, rfl⟩ := e.surjective a
    rw [Dual.eval_apply, Dual.eval_apply, hp, hp, ← hg, ← hg, hxy]
  apply (finBasisOfFinrankEq ℂ E h).ext_elem
  intro i
  have eq := DFunLike.congr_fun H ((finBasisOfFinrankEq ℂ E h).dualBasis i)
  simpa only [Dual.eval_apply, Basis.dualBasis_apply] using eq

/-- Discrete local fibres suffice even for a rectangular system of section ratios. -/
theorem big_from_discrete_ratios {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Sp ℂ) [IsProper π] (L : X.Line)
    (d : ℕ) (hd : 0 < d) (s : X.Raw) (hs : (L^d).Reg s)
    {m : ℕ} (t : Fin m → X.Raw) (ht : ∀ i, (L^d).Reg (t i))
    (u : E → X.pt ℂ) (he : finrank ℂ E = dim X)
    {V : Set E} (ho : IsOpen V) (hn : V.Nonempty)
    (hu : ∀ y ∈ V, π.pt (u y) = Sp.pt (RingHom.id ℂ) ∧ (u y).eval s ≠ 0)
    (ha : ∀ x ∈ V, AnalyticAt ℂ (fun y i => (u y).eval (t i) / (u y).eval s) x)
    (hi : ∀ x ∈ V, ∀ᶠ y in 𝓝 x,
      (∀ i, (u y).eval (t i) / (u y).eval s = (u x).eval (t i) / (u x).eval s) → y = x) :
    Big L := by
  let g : E → Fin m → ℂ := fun y i => (u y).eval (t i) / (u y).eval s
  have iso : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, g y = g x → y = x := by
    intro x hx
    filter_upwards [hi x hx] with y hy h
    exact hy (congrFun h)
  obtain ⟨x,hx,hj⟩ := immersion_exists (f := g) ho hn (fun y hy => (ha y hy).contDiffAt) iso
  obtain ⟨j, -, hsur⟩ := project_minor he (fderiv ℂ g x).toLinearMap hj
  let P : (Fin m → ℂ) →L[ℂ] (Fin (dim X) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j i)
  have hag : AnalyticAt ℂ g x := ha x hx
  refine big_from_chart π L d hd s hs (t ∘ j) (fun i => ht _) u x ?_ ?_ ?_
  · filter_upwards [ho.mem_nhds hx] with y hy using hu y hy
  · exact (P.analyticAt _).comp hag
  · change Function.Surjective (fderiv ℂ (P ∘ g) x)
    rw [(P.hasFDerivAt.comp x hag.differentiableAt.hasFDerivAt).fderiv]
    exact hsur

#print axioms project_minor
#print axioms big_from_discrete_ratios
end
end Positive

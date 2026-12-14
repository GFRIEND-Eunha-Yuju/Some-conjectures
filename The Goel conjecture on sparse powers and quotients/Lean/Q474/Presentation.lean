import Q474.ProjectiveInput
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
namespace Q474

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K]

theorem snc_on_support [IsIntegral X] (π : X ⟶ sp K) [IsProper π] [Smooth π]
    (D : Set X) (h : OAI.NumberTheory.Vojta.Geometry.SNC π D) :
    HasNormalCrossings (vanishing D) ∧ ((vanishing D).support : Set X) = D := by
  have he : ((vanishing D).support : Set X) = D := h.isClosed.closure_eq
  refine ⟨(normalCrossings_iff π _).mpr ?_,he⟩
  rw [he]
  exact ⟨h.nc,rfl⟩

/-- The chosen raw tuple itself, up to renumbering, determines the height.
There is no bounded error in this conversion. -/
theorem tuple_generator {ι : Type} [Fintype ι] {L : X.Line} (r : ι → X.Raw)
    (hr : L.Generates r) :
    ∃ G : Generator X, Represents L G.L ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : X.pt F),
        G.height y = projectiveHeight (fun i => y.eval (r i)) := by
  let e := Iso.refl (sheaf L)
  choose s hs using fun i => lift_global e (hr.reg i)
  let f := Fintype.equivFin ι
  let G : Generator X := ⟨_, (represents_sheaf L).line, _, s ∘ f.symm, by
    intro x
    obtain ⟨i,hi⟩ := hr.exists_isUnit x
    refine ⟨f i,?_⟩
    rw [Function.comp_apply,f.symm_apply_apply,raw_generates e (s i) x trivial,hs]
    exact hi⟩
  refine ⟨G,represents_sheaf L,?_⟩
  intro F _ _ y
  rw [G.height_raw e]
  change projectiveHeight (fun i => y.eval (raw e (s (f.symm i)))) = _
  simp_rw [hs]
  rw [projectiveHeight_eq (Set.finite_range _),projectiveHeight_eq (Set.finite_range _)]
  exact congrArg (fun t : ℝ => t / Module.finrank ℚ F)
    (Height.logHeight_comp_equiv f.symm (fun i => y.eval (r i)))

theorem exact_presentation {ι κ : Type} [Fintype ι] [Fintype κ] {L M : X.Line}
    {A : X.Modules} (rep : Represents L A)
    (r : ι → X.Raw) (s : κ → X.Raw)
    (hr : (L * M).Generates r) (hs : M.Generates s) :
    ∃ H : Presentation A, ∀ (F : Type) [Field F] [NumberField F] (y : X.pt F),
      H.height y = projectiveHeight (fun i => y.eval (r i)) -
        projectiveHeight (fun j => y.eval (s j)) := by
  obtain ⟨P, hP, hp⟩ := tuple_generator r hr
  obtain ⟨Q, hQ, hq⟩ := tuple_generator s hs
  obtain ⟨i⟩ := rep.mul hQ
  obtain ⟨j⟩ := hP
  refine ⟨⟨P,Q,⟨i ≪≫ j.symm⟩⟩,?_⟩
  intro F _ _ y
  exact congrArg₂ (· - ·) (hp F y) (hq F y)

end Q474

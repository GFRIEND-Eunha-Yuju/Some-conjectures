import PositiveFlagImm

open Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 2500000

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model V} {f : E → Fil V} {a : E}

theorem filtration_immersion (hp : ∀ᶠ x in 𝓝 a, M.Positive (f x))
    (hh : ∀ᶠ x in 𝓝 a, Horizontal f x)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, f y = f x → y = x) :
    ∃ᶠ x in 𝓝 a, invisible f x = ⊥ := by
  classical
  let F : E → Flag M := fun x =>
    if h : M.Positive (f x) then ⟨f x,h⟩ else ⟨f a,hp.self_of_nhds⟩
  have he : f =ᶠ[𝓝 a] fun x => (F x).fil := by
    filter_upwards [hp] with x hx
    simp [F,hx]
  have hF : ∀ᶠ x in 𝓝 a, Horizontal (fun z => (F z).fil) x :=
    (hh.and he.eventuallyEq_nhds).mono fun _ h => h.1.congr h.2
  have hI : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, F y = F x → y = x := by
    filter_upwards [hi,he,he.eventuallyEq_nhds] with x hx ex hey
    filter_upwards [hx,hey] with y hy ey
    exact fun e => hy (ey.trans ((congrArg Flag.fil e).trans ex.symm))
  exact ((flag_immersion hF hI).and_eventually he.eventuallyEq_nhds).mono
    fun _ h => (invisible_congr h.2).trans h.1

theorem lifts_immersion {obs : E → Set (Fil V)} (h : M.Lifts obs f a)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, obs y = obs x → y = x) :
    ∃ᶠ x in 𝓝 a, invisible f x = ⊥ := by
  unfold Model.Lifts at h
  refine filtration_immersion (M := M) (h.mono fun _ hx => hx.1)
    (h.mono fun _ hx => hx.2.1) ?_
  filter_upwards [hi,h,h.eventually_nhds] with x hx h₁ h₂
  filter_upwards [hx,h₂] with y hy h₃
  intro e
  apply hy
  rw [h₃.2.2,h₁.2.2,e]

end Positive

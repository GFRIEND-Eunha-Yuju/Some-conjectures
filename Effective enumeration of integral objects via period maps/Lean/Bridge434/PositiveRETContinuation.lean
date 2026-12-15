import PositiveRETNormalMaps
import PositivePeriodChart

open AlgebraicGeometry CategoryTheory Topology Filter Q478.Hodge
open OAI.NumberTheory.Transcendence.Analytic

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

variable (X : SchFT ℂ) [IsQuasiProjective X.π] [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {D : Type*} [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    {U : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)

include hn hz ho hc

theorem ret_open_maps {f g : U → D} (hf : ∀ y, HolAt f y) (hg : ∀ y, HolAt g y)
    (V : Set U) (hv : IsOpen V) (hne : V.Nonempty) (he : Set.EqOn f g V) : f = g := by
  obtain ⟨x, hx⟩ := hne
  let F (p : U → D) := Function.extend Subtype.val p (fun _ : X.ratPt => p x)
  have e (p : U → D) (y : U) : F p y.val = p y :=
    Subtype.val_injective.extend_apply p _ y
  have H (p : U → D) (hp : ∀ y, HolAt p y) (y : X.ratPt) (hy : y ∈ U) : HolAt (F p) y := by
    apply (regAt_restrict (x := (⟨y, hy⟩ : U)) (f := F p) (ho.mem_nhds hy)).mp
    rw [show U.domRestrict (F p) = p from funext (e p)]
    exact hp _
  have eq : F f =ᶠ[𝓝 x.val] F g := by
    filter_upwards [(ho.isOpenMap_subtype_val V hv).eventually_mem
      (show x.val ∈ Subtype.val '' V from ⟨x, hx, rfl⟩)] with y hy
    obtain ⟨z, hz', rfl⟩ := hy
    exact (e f z).trans ((he hz').trans (e g z).symm)
  have h := ret_normal_maps X hn hz ho hc (H f hf) (H g hg) x.property eq
  exact funext fun y => (e f y).symm.trans ((h y.property).trans (e g y))

variable {G : Type*} [Group G] [MulAction G D]
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
include hs

theorem ret_chart_continuation {f : U → D} (hf : ∀ y, HolAt f y) :
    chartContinuation G f := by
  intro g V hv hne he
  have h : (fun y => g • f y) = f :=
    ret_open_maps X hn hz ho hc (f := fun y => g • f y)
      (fun y => (hs g (f y)).comp (hf y)) hf V hv hne (fun y hy => he y hy)
  exact congrFun h

theorem ret_period_extend {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Plots A] [Plots B] {f : A → D} {t : B → D} {p : U → A} {q : U → B}
    (hf : ∀ y, HolAt f y) (ht : ∀ y, HolAt t y)
    (hp : ∀ y, HolAt p y) (hq : ∀ y, HolAt q y) :
    ∀ (g : G) (V : Set U), IsOpen V → V.Nonempty →
      Set.EqOn (fun y => g • f (p y)) (t ∘ q) V →
      (fun y => g • f (p y)) = t ∘ q := by
  intro g
  exact ret_open_maps X hn hz ho hc (f := fun y => g • f (p y)) (g := t ∘ q)
    (fun y => (hs g _).comp ((hf _).comp (hp y))) (fun y => (ht _).comp (hq y))

#print axioms ret_chart_continuation
#print axioms ret_period_extend
end Positive

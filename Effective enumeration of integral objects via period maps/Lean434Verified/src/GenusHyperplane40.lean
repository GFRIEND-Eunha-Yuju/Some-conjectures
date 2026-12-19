import DengVBAlgebraize

/-! # Generation from one Cartier slice, without a vanishing theorem upstairs

At a point of a Cartier slice use the restriction exact sequence. Vanishing
and generation on the slice together with finiteness of H¹ of ONE sufficiently
large ambient twist force a lift by minimizing the ambient H¹ dimension. This
argument neither assumes an ambient model nor requires the slice to be an
isolated point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.AlgebraicBlocks
open FinitePresent
namespace CartierSlice
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
    {M N Q : ModSh.{0,0,0} R}

/-- Injectivity in degree one suffices to lift all global sections. -/
theorem lift_of_injective {u : M.Hom N} {v : N.Hom Q} (e : ModSh.ShortExact u v)
    (h : Injective (u.H 1)) : Surjective v.sections := by
  intro t
  have hz : e.conn (i := 0) (j := 1) rfl (Q.hZero t) = 0 := by
    apply h
    rw [map_zero]
    exact (e.les.left (i := 0) (j := 1) rfl).apply_apply_eq_zero (Q.hZero t)
  obtain ⟨z,hz⟩ := (e.les.right (i := 0) (j := 1) rfl (Q.hZero t)).mp hz
  obtain ⟨s,rfl⟩ := N.hZero.surjective z
  exact ⟨s,Q.hZero.injective (by rwa [← v.H_hZero])⟩

/-- Nakayama only at the chosen point: no assumption that the kernel is
supported on a point, or that the kernel itself is generated. -/
theorem span_at_slice [∀ x, IsLocalRing (R x)] (x : X) {u : M.Hom N} {v : N.Hom Q}
    (e : ModSh.ShortExact u v) (hf : N.FTAt x)
    (hx : LinearMap.range (u x) ≤ IsLocalRing.maximalIdeal (R x) • (⊤ : Submodule (R x) (N x)))
    (hg : Q.Generated) (hi : Injective (u.H 1)) :
    Submodule.span (R x) (Set.range fun t : N.Sections => t x ()) = ⊤ := by
  let W := Submodule.span (R x) (Set.range fun t : N.Sections => t x ())
  have hm : W.map (v x) = ⊤ := by
    refine top_unique ((hg x trivial).ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨t,ht,rfl⟩
    let a := Sheets.mkGlobal Q.sheets t (Sheets.global_of_regAt fun y ↦ ht (Set.mem_univ y))
    obtain ⟨b,hb⟩ := lift_of_injective e hi a
    exact ⟨b x (), Submodule.subset_span ⟨b,rfl⟩, congrArg (fun z ↦ z x ()) hb⟩
  apply top_unique
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hf.finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (R x)) bot_ne_top).ge ?_
  have he : W ⊔ LinearMap.ker (v x) = ⊤ := by
    rw [← Submodule.comap_map_eq, hm, Submodule.comap_top]
  rw [LinearMap.exact_iff.mp (e.exact x)] at he
  exact he.ge.trans (sup_le_sup_left hx W)

variable {k : Type} [Field k] (α : k →+* R.Sections)

def FinH1 (P : ModSh.{0,0,0} R) : Prop :=
  letI := P.scalar α
  Module.Finite k (P.H 1)

def h1dim (P : ModSh.{0,0,0} R) : ℕ :=
  letI := P.scalar α
  Module.finrank k (P.H 1)

/-- The minimum is taken only over the finite terms. Surjectivity propagates
finiteness one step, so the successor of a minimizer has the same dimension. -/
theorem stable (P : ℕ → ModSh.{0,0,0} R) (u : ∀ n, (P n).Hom (P (n+1))) (a : ℕ)
    (hf : ∃ n ≥ a, FinH1 α (P n)) (hs : ∀ n ≥ a, Surjective ((u n).H 1)) :
    ∃ n ≥ a, Injective ((u n).H 1) := by
  classical
  let S : ℕ → Prop := fun d ↦ ∃ n ≥ a, FinH1 α (P n) ∧ h1dim α (P n) = d
  have hS : ∃ d, S d := by
    obtain ⟨n,hn,hf⟩ := hf
    exact ⟨_,n,hn,hf,rfl⟩
  obtain ⟨n,hn,hnf,hnr⟩ := Nat.find_spec hS
  let _ := (P n).scalar α
  let _ := (P (n+1)).scalar α
  let _ : Module.Finite k ((P n).H 1) := hnf
  let f := (u n).HLinear α 1
  have hsur : Surjective f := hs n hn
  let _ : Module.Finite k ((P (n+1)).H 1) := Module.Finite.of_surjective f hsur
  have he : h1dim α (P n) = h1dim α (P (n+1)) := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hsur)
    rw [hnr]
    exact Nat.find_min' hS ⟨n+1, Nat.le.step hn, inferInstanceAs (Module.Finite k ((P (n+1)).H 1)), rfl⟩
  exact ⟨n,hn,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) he).mpr hsur⟩

/-- No cohomological vanishing on any twist of M is required. -/
theorem span_from_slices [∀ x, IsLocalRing (R x)] (x : X) (hM : M.VB)
    (L : ℕ → LineBundle R) (Q₀ : ℕ → ModSh.{0,0,0} R)
    (u : ∀ n, (M.twist (L n)).Hom (M.twist (L (n+1))))
    (v : ∀ n, (M.twist (L (n+1))).Hom (Q₀ n))
    (e : ∀ n, ModSh.ShortExact (u n) (v n))
    (hx : ∀ n, LinearMap.range (u n x) ≤ IsLocalRing.maximalIdeal (R x) •
      (⊤ : Submodule (R x) (M.twist (L (n+1)) x)))
    (hf : ∃ᶠ n : ℕ in atTop, FinH1 α (M.twist (L n)))
    (hq : ∀ᶠ n : ℕ in atTop, (Q₀ n).Generated ∧ Subsingleton ((Q₀ n).H 1)) :
    lineSpan M x = ⊤ := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hq
  obtain ⟨b,hb,hf⟩ := (hf.and_eventually (eventually_ge_atTop a)).exists
  obtain ⟨n,hn,hi⟩ := stable α (fun n ↦ M.twist (L n)) u a ⟨b,hf,hb⟩
    (fun j hj ↦ Cx.surj_of_exact_zero ((e j).les.mid 1) (ha j hj).2)
  have hg := span_at_slice x (e n) ((hM.twist _).ft x) (hx n) (ha n hn).1 hi
  refine top_unique (hg.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨t,rfl⟩
  let s : M.Raw := fun y ↦ t y ()
  have ht : M.TwRegOn (L (n+1))⁻¹⁻¹ Set.univ s := by
    rw [inv_inv]; exact fun y _ ↦ t.isGlobal.regAt y
  exact ⟨⟨(L (n+1))⁻¹,ModSh.homOfLine s ht⟩,one_smul (R x) (s x)⟩

#print axioms span_from_slices
end CartierSlice
end Positive.Active.Deng.AlgebraicBlocks
end

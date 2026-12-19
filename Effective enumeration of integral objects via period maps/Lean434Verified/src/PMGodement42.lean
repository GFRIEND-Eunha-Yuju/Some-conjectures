import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
import OAI.NumberTheory.Transcendence.Geo.Topos.AbExactOn
import Mathlib.Topology.Compactness.Compact

/-!
# Local representatives of degree-one Godement cohomology on `TopSite`

A primitive here is a possibly discontinuous family of stalk elements. Its
*differences* are actual sections. We distinguish a cover depending on the
class (no vanishing hypothesis) from one fixed in advance (only degree one
needs to vanish on the members; nothing is assumed on their intersections).
-/

noncomputable section
open OAI.NumberTheory.Transcendence TopologicalSpace Topology Filter Site
set_option autoImplicit false
namespace Positive.Godement42

variable {X : Type} [TopologicalSpace X]

private theorem eventually_of_germ {D : X → Type*} {s t : ∀ x, D x} {x : X}
    (e : G.global (S := TopSite X) s x = G.global (S := TopSite X) t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  let h : (TopSite X).ptOver (⊤ : Opens X) x := ⟨trivial⟩
  rw [G.global_eq_germ (S := TopSite X) s h, G.global_eq_germ (S := TopSite X) t h, G.germ_eq] at e
  obtain ⟨V, hx, _, _, he⟩ := e
  exact (TopSite.eventually_mem hx.down).mono fun y hy => he y ⟨hy⟩

private theorem represents_germ {D : X → Type*} [∀ x, Nonempty (D x)] {x : X}
    (z : G (S := TopSite X) D x) :
    ∃ s : ∀ y, D y, G.global (S := TopSite X) s x = z := by
  induction z using G.inductionOn with
  | of_germ U f hx =>
    obtain ⟨s, hs⟩ := TopSite.exists_extend f
    exact ⟨s, (G.global_eq_germ s hx).trans (G.germ_congr fun y hy => hs y hy)⟩

variable {R : RingSh (TopSite X)} {M : ModSh R}

/-- The pointwise kernel of the discontinuous coboundary is precisely regularity. -/
theorem regular_iff (M : ModSh R) (t : M.Raw) (x : X) :
    M.RegAt x t ↔ M.ab.δ0 t x = 0 := by
  rw [AbSh.δ0_apply, sub_eq_zero]
  constructor
  · rintro ⟨U,hx,h⟩
    let p : (TopSite X).ptOver U x := ⟨hx⟩
    exact (G.global_eq_germ t p).trans (M.sheets.coact_good h p).symm
  · intro e
    obtain ⟨s, hs, he⟩ := M.exists_regAt (t x)
    apply hs.congr
    apply eventually_of_germ
    obtain ⟨U,hx,h⟩ := hs
    let p : (TopSite X).ptOver U x := ⟨hx⟩
    have a : G.global (S := TopSite X) s x = M.sheets.coact x (s x) :=
      (G.global_eq_germ s p).trans (M.sheets.coact_good h p).symm
    rw [a, he]
    exact e.symm

/-- A low-column cycle is a coboundary near any point: lift its germ and
use the degree-one equation to spread the lift to a neighborhood. -/
theorem primitive_near {z : M.ab.D1} (hz : M.ab.δ1 z = 0) (x : X) :
    ∃ (U : Opens X) (t : M.Raw), x ∈ U ∧ ∀ y ∈ U, M.ab.δ0 t y = z y := by
  obtain ⟨t,ht⟩ := represents_germ (D := fun p => M.ab.stalk p) (x := x) (z x)
  have h := congrFun hz x
  rw [AbSh.δ1_apply, ← ht, G.dup_global, G.map_global, Pi.zero_apply] at h
  have e : G.global z x = G.global (M.ab.δ0 t) x := by
    rw [show G.global (M.ab.δ0 t) x = G.global (G.global t) x -
        G.global (fun p => M.ab.sheets.coact p (t p)) x from
          G.global_sub (G.global t) (fun p => M.ab.sheets.coact p (t p)) x]
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
    exact h
  obtain ⟨U,hx,hu⟩ := TopSite.exists_open_forall (eventually_of_germ e.symm)
  exact ⟨U,t,hx,hu⟩

private def terminal (U : Opens X) : ((TopSite X).yon U).Hom (Sh.const (TopSite X) Unit) :=
  ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩

/-- Only the vanishing of `H¹` on `U` is used, not a Leray cover. -/
theorem primitive_on {z : M.ab.D1} (hz : M.ab.δ1 z = 0) (U : Opens X)
    (hv : Subsingleton (M.HOn ((TopSite X).yon U) 1)) :
    ∃ t : M.Raw, ∀ x ∈ U, M.ab.δ0 t x = z x := by
  let A := M.ab
  let V := (TopSite X).yon U
  let k := terminal U
  obtain ⟨w,hw⟩ := A.read1_bijective.2 z
  have hc : A.δ _ 1 w = 0 := by
    apply A.read2_bijective.1
    rw [A.read2_δ, hw, map_zero]
    exact hz
  have hV := ((A.asSingle 0).vanishes_iff V 0 (i := 1) rfl).mp hv
  obtain ⟨v,hv'⟩ := (hV ((A.step 1).res k w)).mp (by rw [A.δ_res, hc, map_zero])
  obtain ⟨t,ht⟩ := TopSite.exists_extend (U := U) (A.extractSky V v)
  obtain ⟨u,hu⟩ := A.read0_bijective.2 t
  have e : (A.step 0).res k u = v := by
    apply (A.extractSky_bijective V).1
    exact funext fun x => funext fun p => (congrFun hu x).trans (ht x p)
  have he : (A.step 1).res k (A.δ _ 0 u) = (A.step 1).res k w := by
    rw [← A.δ_res k 0, e, hv']
  refine ⟨t,fun x hx => ?_⟩
  change A.δ0 t x = z x
  rw [← hu, ← hw, ← A.read1_δ]
  exact congrFun (congrFun (congrArg ((A.step 0).extractSky V) he) x) ⟨hx⟩

private theorem germ_of_eventually {D : X → Type*} {s t : ∀ x, D x} {x : X}
    (h : ∀ᶠ y in 𝓝 x, s y = t y) :
    G.global (S := TopSite X) s x = G.global (S := TopSite X) t x := by
  obtain ⟨V,hx,he⟩ := TopSite.exists_open_forall h
  let p : (TopSite X).ptOver V x := ⟨hx⟩
  rw [G.global_eq_germ s p, G.global_eq_germ t p]
  exact G.germ_congr fun y hy => he y hy.down

variable {ι : Type*}

/-- A locally exact raw Godement 1-cochain is a cycle. -/
theorem cycle_of_primitives (U : ι → Opens X) (cover : ∀ x, ∃ i, x ∈ U i)
    (z : M.ab.D1) (t : ι → M.Raw) (ht : ∀ i, ∀ x ∈ U i, M.ab.δ0 (t i) x = z x) :
    M.ab.δ1 z = 0 := by
  funext x
  obtain ⟨i,hi⟩ := cover x
  have he : ∀ᶠ y in 𝓝 x, M.ab.δ0 (t i) y = z y :=
    (TopSite.eventually_mem hi).mono (ht i)
  have hd := congrFun (M.ab.δ1_δ0 (t i)) x
  rw [AbSh.δ1_apply, germ_of_eventually he, ht i x hi] at hd
  rw [AbSh.δ1_apply]
  exact hd

/-- Čech to Godement with the convention `c i j = t i - t j`. No acyclicity,
finiteness, or separation assumption is needed for this direction. -/
theorem of_cocycle (U : ι → Opens X) (cover : ∀ x, ∃ i, x ∈ U i)
    (c : ι → ι → M.Raw)
    (reg : ∀ i j x, x ∈ U i → x ∈ U j → M.RegAt x (c i j))
    (tri : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x + c j k x = c i k x) :
    ∃ z : M.ab.D1, M.ab.δ1 z = 0 ∧ ∃ t : ι → M.Raw,
      (∀ i, ∀ x ∈ U i, M.ab.δ0 (t i) x = z x) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → t i x - t j x = c i j x) := by
  obtain ⟨pick, hp⟩ := Classical.axiomOfChoice cover
  let t : ι → M.Raw := fun i x => c i (pick x) x
  have diff (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      t i x - t j x = c i j x :=
    (eq_sub_iff_add_eq.mpr (tri i j (pick x) x hi hj (hp x))).symm
  have agree (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      M.ab.δ0 (t i) x = M.ab.δ0 (t j) x := by
    have hr : M.RegAt x (t i - t j) := (reg i j x hi hj).congr
      (((TopSite.eventually_mem hi).and (TopSite.eventually_mem hj)).mono
        fun y hy => (diff i j y hy.1 hy.2).symm)
    have h := (regular_iff M _ _).mp hr
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
    exact h
  let z : M.ab.D1 := fun x => M.ab.δ0 (t (pick x)) x
  have ht (i : ι) (x : X) (hi : x ∈ U i) : M.ab.δ0 (t i) x = z x :=
    agree i (pick x) x hi (hp x)
  exact ⟨z, cycle_of_primitives (M := M) U cover z t ht, t, ht, diff⟩

end Positive.Godement42

import ArcRestriction

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

namespace PolyDisc

variable {n : ℕ} {R s : ℝ}

def base (n : ℕ) (hs : 0 < s) (hsR : s < R) : Fin n → punctured R :=
  fun _ => Disc.point hs hsR

def proj (i : Fin n) : C((Fin n → punctured R), punctured R) :=
  ⟨fun z => z i, continuous_apply i⟩

def axis (hs : 0 < s) (hsR : s < R) (i : Fin n) :
    Path (base n hs hsR) (base n hs hsR) := by
  let paths : ∀ j : Fin n, Path (base n hs hsR j) (base n hs hsR j) :=
    fun j => if j = i then Disc.generator hs hsR else Path.refl (Disc.point hs hsR)
  exact Path.pi paths

def generator (hs : 0 < s) (hsR : s < R) :
    FundamentalGroup (punctured R) (Disc.point hs hsR) :=
  FundamentalGroup.fromPath (.mk (Disc.generator hs hsR))

def axisClass (hs : 0 < s) (hsR : s < R) (i : Fin n) :
    FundamentalGroup (Fin n → punctured R) (base n hs hsR) :=
  FundamentalGroup.fromPath (.mk (axis hs hsR i))

def zword {G : Type} [Group G] (T : Fin n → G) (a : Fin n → ℤ) : G :=
  (List.ofFn fun i => T i ^ a i).prod

theorem map_axis (hs : 0 < s) (hsR : s < R) (i j : Fin n) :
    FundamentalGroup.map (proj (R := R) j) (base n hs hsR)
        (axisClass (n := n) hs hsR i) =
      if j = i then generator hs hsR else 1 := by
  have hpath : (axis hs hsR i).map (proj (R := R) j).continuous =
      if j = i then Disc.generator hs hsR else Path.refl (Disc.point hs hsR) := by
    apply Path.ext
    funext t
    change (if j = i then Disc.generator hs hsR else
      Path.refl (Disc.point hs hsR)) t = _
    by_cases h : j = i <;> simp [h]
  change FundamentalGroup.fromPath (.mk ((axis hs hsR i).map (proj (R := R) j).continuous)) = _
  rw [hpath]
  split <;> rfl

/-- Homotopy classes on this product are detected by their projections. -/
theorem ext_proj {x : Fin n → punctured R} {a b : FundamentalGroup _ x}
    (h : ∀ i, FundamentalGroup.map (proj i) x a = FundamentalGroup.map (proj i) x b) :
    a = b := by
  have hh : (fun i => Path.Homotopic.proj i a.toPath) =
      (fun i => Path.Homotopic.proj i b.toPath) := funext h
  change a.toPath = b.toPath
  exact (Path.Homotopic.pi_proj a.toPath).symm.trans <|
    (congrArg Path.Homotopic.pi hh).trans (Path.Homotopic.pi_proj b.toPath)

variable {G H : Type} [Group G] [Group H]

theorem map_zword (f : G →* H) (T : Fin n → G) (a : Fin n → ℤ) :
    f (zword T a) = zword (fun i => f (T i)) a := by
  simp [zword, map_list_prod, List.map_ofFn, Function.comp_def]

theorem zword_one (a : Fin n → ℤ) : zword (fun _ => (1 : G)) a = 1 := by
  simp [zword]

theorem zword_single (a : Fin n → ℤ) (g : G) (j : Fin n) :
    zword (fun i => if j = i then g else 1) a = g ^ a j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [zword, List.ofFn_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simpa [zword, List.ofFn_succ] using ih (fun i => a i.succ) k

theorem map_axis_zword (hs : 0 < s) (hsR : s < R) (a : Fin n → ℤ) (j : Fin n) :
    FundamentalGroup.map (proj j) (base n hs hsR) (zword (axisClass hs hsR) a) =
      generator hs hsR ^ a j := by
  simp only [map_zword, map_axis, zword_single]

/-- All loops are integer words in the axis meridians. The argument also
covers the empty product. No presentation of a fundamental group is assumed. -/
theorem exists_zword (hs : 0 < s) (hsR : s < R)
    (γ : FundamentalGroup _ (base n hs hsR)) :
    ∃ a : Fin n → ℤ, γ = zword (axisClass hs hsR) a := by
  have hex (i : Fin n) : ∃ k : ℤ,
      FundamentalGroup.map (proj i) (base n hs hsR) γ = generator hs hsR ^ k :=
    Disc.exists_zpow hs hsR _
  choose a ha using hex
  refine ⟨a, ext_proj fun i => ?_⟩
  rw [map_axis_zword, ha]

/-- Arbitrary target groups are allowed, including noncommutative ones. -/
theorem eq_one_iff_axes (hs : 0 < s) (hsR : s < R)
    (τ : FundamentalGroup _ (base n hs hsR) →* G) :
    τ = 1 ↔ ∀ i, τ (axisClass hs hsR i) = 1 := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    apply MonoidHom.ext
    intro γ
    obtain ⟨a,rfl⟩ := exists_zword hs hsR γ
    rw [map_zword, funext h, zword_one]
    rfl

/-- A principal covering pulled back to the product of punctured discs has
a continuous section precisely when its monodromy vanishes on each axis. -/
theorem axes_iff_section {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    {π : E → X} {act : G → E → E}
    (hs : 0 < s) (hsR : s < R) (hπ : IsCoveringMap π) (D : Deck π act) (e : E)
    {K : Subgroup G} {τ : FundamentalGroup X (π e) →* K}
    (hτ : ∀ γ, act (τ γ).val⁻¹ e = (hπ.monodromyPerm (π e) γ ⟨e,rfl⟩).val)
    (f : C((Fin n → punctured R),X)) (r : Path (π e) (f (base n hs hsR))) :
    (∀ i, restrictRep τ f (a := base n hs hsR) r (axisClass hs hsR i) = 1) ↔
      ∃ F : C((Fin n → punctured R),E), ∀ z, π (F z) = f z := by
  let : PathConnectedSpace (punctured R) := Disc.pathConnected (hs.trans hsR)
  let : LocallyPathConnectedSpace (punctured R) := Disc.locallyPathConnected R
  rw [← eq_one_iff_axes, restrictRep_eq_one_iff_section hπ D e hτ f r]

/-- A trivial-axis test detects a deck-equivariant product, including the
actual topology of the total space. -/
theorem axes_iff_frameProduct {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace G] [DiscreteTopology G] {π : E → X} {act : G → E → E}
    (hs : 0 < s) (hsR : s < R) (hπ : IsCoveringMap π) (D : Deck π act) (e : E)
    {K : Subgroup G} {τ : FundamentalGroup X (π e) →* K}
    (hτ : ∀ γ, act (τ γ).val⁻¹ e = (hπ.monodromyPerm (π e) γ ⟨e,rfl⟩).val)
    (f : C((Fin n → punctured R),X)) (r : Path (π e) (f (base n hs hsR))) :
    (∀ i, restrictRep τ f (a := base n hs hsR) r (axisClass hs hsR i) = 1) ↔
      FrameProduct π act f :=
  (axes_iff_section hs hsR hπ D e hτ f r).trans (section_iff_frameProduct hπ D f)

end PolyDisc

end
end Positive.Active

import Q473.CountBridge.GeneralType
import Q473.HeightBridge.ChartRings
import Q473.HeightBridge.AbsoluteDifferentials
import Q473.HeightBridge.TopForms

open AlgebraicGeometry CategoryTheory Module Q473.Height
namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem regular_stalk_coefficient {S F : Type} [CommRing S] [Algebra ℚ S]
    [Field F] [CharZero F] [Algebra k F] [Algebra S F]
    (b : Basis (Fin (n+1)) F Ω[F⁄k]) (B : Basis (Fin (n+1)) S Ω[S⁄ℚ])
    {J : F} (hne : J ≠ 0)
    (hJ : J = (b.map (absoluteDifferentials k F)).det
      (fun i => KaehlerDifferential.map ℚ ℚ S F (B i)))
    (a : S) (g : Fin (n+1) → S) (m : ℕ) :
    algebraMap S F a * (b.det (fun i =>
      KaehlerDifferential.D k F (algebraMap S F (g i)))) ^ m / J ^ m ∈
        (algebraMap S F).range := by
  have hlinear : ∀ (r : S) (ω : Ω[S⁄ℚ]),
      KaehlerDifferential.map ℚ ℚ S F (r • ω) =
        algebraMap S F r • KaehlerDifferential.map ℚ ℚ S F ω := by
    intro r ω
    rw [map_smul, algebraMap_smul]
  have hdet := det_on_mapped_basis b (absoluteDifferentials k F)
    (fun i => KaehlerDifferential.D k F (algebraMap S F (g i)))
  simp only [absoluteDifferentials_D] at hdet
  rw [← hdet]
  have hr := regular_coefficient_of_frame (algebraMap S F)
    (KaehlerDifferential.map ℚ ℚ S F).toAddMonoidHom hlinear
    (b.map (absoluteDifferentials k F)) (fun i => KaehlerDifferential.D ℚ S (g i))
    B hne hJ a m
  change algebraMap S F a * ((b.map (absoluteDifferentials k F)).det
    (fun i => KaehlerDifferential.map ℚ ℚ S F (KaehlerDifferential.D ℚ S (g i)))) ^ m /
      J ^ m ∈ (algebraMap S F).range at hr
  simpa only [KaehlerDifferential.map_D] using hr

variable {X : Scheme.{0}} [IsIntegral X] [Algebra k X.functionField]
    [CharZero X.functionField] {A : Type*}

def StalkFrame (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    (L : LineAtlas k X.functionField A) (U : A → Set X) : Prop :=
  ∀ a, ∀ x ∈ U a, ∃ _ : Algebra ℚ (X.presheaf.stalk x),
    ∃ B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ],
      L.J a = (b.map (absoluteDifferentials k X.functionField)).det
        (fun i => KaehlerDifferential.map ℚ ℚ (X.presheaf.stalk x) X.functionField (B i))

theorem LineAtlasGrowth (z : X ⟶ ptSpec k)
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    {c : ℝ} (growth : CanonicalGrowthData z n b c)
    (L : LineAtlas k X.functionField A) (U : A → Set X)
    (hchart : ∀ a f, (∀ x ∈ U a, f ∈ ChartRings.stalkRing X x) → f ∈ L.chart a)
    (hframe : StalkFrame (X := X) b L U)
    (hfinite : ∀ m, FiniteDimensional k ↥(L.V m)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n+1) ≤ Module.finrank k ↥(L.V m) := by
  intro N
  obtain ⟨m, hm, V, hV, hdim, hlocal⟩ := growth N
  have hle : V ≤ L.V m := by
    intro f hf a
    apply hchart a (f / L.J a ^ m)
    intro x hx
    obtain ⟨r, g, h⟩ := hlocal f hf x
    obtain ⟨hQ, B, hB⟩ := hframe a x hx
    rw [h]
    exact regular_stalk_coefficient b B (L.J_ne a) hB r g m
  let _ := hfinite m
  refine ⟨m, hm, hdim.trans ?_⟩
  exact_mod_cast Submodule.finrank_mono hle

end Q473.CountBridge

import TestTop60Regular

/-! Global comparison with the actual divisorial module, preserving the
coefficient of every rational form. Surjectivity at arbitrary points is
proved by extension across codimension ≥ 2. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence Filter Topology
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55 Q478.Wall58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] fieldModule

section
variable (V : ComplexVariety) (hn : V.IsNormal) (K : WeilDivisor V.scheme)
  {M : ModSh.{0,0,0} V.scheme.𝒪} (f : M.Hom (ratSheaf V.scheme))
  (h₁ : ∀ (E : PrimeDivisor V.scheme) (a : V.scheme.functionFieldˣ),
    (∃ u, f E.1 u = a.val) ↔ 0 ≤ V.scheme.ord a.val E.1 + K E)

include h₁ in
private lemma coefficient_mem (x : V.scheme) (v : M x) : f x v ∈ divSub V hn K x := by
  obtain ⟨s,hs,rfl⟩ := M.exists_regAt v
  have h := (fieldGerms V.scheme).regAt_modSh.mp (f.regAt hs)
  rw [mem_stalk_iff]
  filter_upwards [h] with y hy
  by_cases hz : f x (s x) = 0
  · exact Or.inl hz
  right
  rintro E rfl
  exact (h₁ E (Units.mk0 _ hz)).mp ⟨s E.1,hy⟩

include h₁ in
private lemma coefficient_surj (x : V.scheme) (s : M.Raw) (hs : M.RegAt x s)
    (hgen : ∀ᶠ y in 𝓝 x, Surjective (fun r : V.scheme.Os y ↦ r • s y))
    (hc : (f x (s x) : V.scheme.functionField) ≠ 0)
    (b : V.scheme.functionField) (hb : b ∈ divSub V hn K x) : ∃ u, f x u = b := by
  by_cases hz : b = 0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  let c : V.scheme.functionField := f x (s x)
  have h := (fieldGerms V.scheme).regAt_modSh.mp (f.regAt hs)
  obtain ⟨U,hx,hU⟩ := TopSite.exists_open_forall
    (((mem_stalk_iff V hn K x b).mp hb).and (hgen.and h))
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  have hreg (y : V.scheme) (hy : y ∈ U) (he : Order.coheight y = 1) :
      0 ≤ V.scheme.ord (b * c⁻¹) y := by
    obtain ⟨hyb,hg,hyc⟩ := hU y hy
    obtain ⟨u,hu⟩ := (h₁ ⟨y,he⟩ (Units.mk0 b hz)).mpr (hyb.resolve_left hz ⟨y,he⟩ rfl)
    obtain ⟨a,ha⟩ := hg u
    have eq : algebraMap (V.scheme.presheaf.stalk y) V.scheme.functionField a * c = b := by
      change f y (s y) = c at hyc
      rw [← hyc]
      exact (map_smul (f y) a (s y)).symm.trans ((congrArg (f y) ha).trans hu)
    have ne : a ≠ 0 := fun ha ↦ hz (eq.symm.trans (by rw [ha,map_zero,zero_mul]))
    rw [← eq,mul_inv_cancel_right₀ hc,ord_local V y he ne]
    positivity
  obtain ⟨r,hr⟩ := exists_section_of_ord_nonneg V.scheme hn U (b*c⁻¹)
    (mul_ne_zero hz (inv_ne_zero hc)) hreg
  change V.scheme.germToFunctionField U r = b*c⁻¹ at hr
  refine ⟨V.scheme.germOs U x hx r • s x,?_⟩
  rw [map_smul]
  change algebraMap (V.scheme.presheaf.stalk x) V.scheme.functionField
    (V.scheme.presheaf.germ U x hx r) * c = b
  rw [V.scheme.algebraMap_germ_eq_germToFunctionField hx r,hr,inv_mul_cancel_right₀ hc]
end

variable (B : SNC ℂ) [IsIntegral B.bar.X] {d : ℕ}

lemma normal : (variety B).IsNormal := OAI.NumberTheory.Vojta.Geometry.normal_of_smooth B.bar.π

/-- No extra frame, comparison, or Cartier hypothesis on K. The coefficient
on every stalk is the one prescribed by the same rational top form ω. -/
theorem compare_canonical (hd : topologicalKrullDim B.bar.X = d)
    {ω : RationalTopForms (variety B) d} {K : WeilDivisor B.bar.X}
    (hK : IsDivisorOfForm (variety B) d ω K) :
    ∃ e : (plainForms B d).Equiv (divMod (variety B) (normal B) K),
      ∀ x u, (e x u).val • ω = rational B x d u := by
  obtain ⟨f,hi,he,hr⟩ := coefficients B hd hK.1
  have h₁ := fun (E : PrimeDivisor B.bar.X) (a : B.bar.X.functionFieldˣ) ↦
    (hr E.1 a.val).trans (hK.2 E a)
  let g := f.codRestrict (divSub (variety B) (normal B) K)
    (coefficient_mem (variety B) (normal B) K f h₁)
  have hg (x) : Bijective (g x) := by
    refine ⟨fun _ _ h ↦ hi x (congrArg Subtype.val h),?_⟩
    obtain ⟨s,hs,hh⟩ := local_wedge B hd x
    have hc : f x (s x) ≠ 0 := by
      intro hz
      have ez := hi x (hz.trans (map_zero _).symm)
      have hh' : (1 : B.bar.X.Os x) = 0 := hh.self_of_nhds.1.injective
        ((one_smul _ _).trans (ez.trans (zero_smul _ _).symm))
      exact one_ne_zero hh'
    rintro ⟨b,hb⟩
    obtain ⟨u,hu⟩ := coefficient_surj (variety B) (normal B) K f h₁ x s hs
      (hh.mono fun _ hy ↦ hy.1.surjective) hc b hb
    exact ⟨u,Subtype.ext hu⟩
  exact ⟨ModSh.Equiv.ofBijective g hg,he⟩

end Q478.Top60

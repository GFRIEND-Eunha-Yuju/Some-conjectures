import HiggsGrowth

/-! # From restriction dimensions to the model tests of §4

The growth assumption uses untwisted powers only. It allows equality,
arbitrarily sparse degrees, and a different hyperplane on each model.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Q478.Cover Q478.Cover.BoundaryInertia Filter
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
namespace Higgs

variable {Z : Scheme.{0}} {K W : Z.Line} {M V : ModSh.{0,0,0} Z.𝒪}

/-- Relative growth on a single Cartier divisor of the comparison line. -/
def SliceGrowth (π : Z ⟶ Sp ℂ) (W K : Z.Line) (l : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (j : T ⟶ Z) (_ : IsClosedImmersion j) (s : Z.Raw), Cut j K s ∧
    ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ 0 < hd π (W ^ a) ∧
      (a : ℤ) * hd (j ≫ π) (j.lineMap (W ^ a)) ≤ (l : ℤ) * hd π (W ^ a)

variable [IsIntegral Z]

/-- Spend one fewer layer than the integer quotient. The constant error
in the numerator keeps the limiting slope exactly `l`, including equality. -/
theorem Grading.TwistedSections.of_slice_growth {π : Z ⟶ Sp ℂ} [IsProjective π]
    {C : Grading M V} {l : ℕ} (hl : 0 < l) (hk : K.GloballyGenerated)
    (hg : SliceGrowth π C.weight K l) : C.TwistedSections K l := by
  obtain ⟨T,j,hj,s,hc,hg⟩ := hg
  refine ⟨1,l+l,fun r => ?_⟩
  obtain ⟨a,ha,hpos,hbd⟩ := hg ((r + 1) * l)
  have hq := (Nat.le_div_iff_mul_le hl).mpr ha
  let b := a / l - 1
  have hqb : a / l = b + 1 := by dsimp [b]; omega
  have h₁ := Nat.div_mul_le_self a l
  have h₂ := Nat.mod_add_div a l
  have h₃ := Nat.mod_lt a hl
  rw [hqb, Nat.add_mul, one_mul, Nat.mul_comm b] at h₁
  rw [hqb, Nat.mul_add, mul_one] at h₂
  have hba : l * b < a := by omega
  refine ⟨a,b,by omega,by omega,by omega,hom_of_eff ?_⟩
  have hba' : (l : ℤ) * b < a := by exact_mod_cast hba
  have hloss := hd_loss π hc hk (C.weight ^ a) b
  have he : Eff (C.weight ^ a / K ^ b) := by
    apply (eff_iff_hd π).mpr
    by_contra! hne
    have hle : hd π (C.weight ^ a) ≤ (b : ℤ) * hd (j ≫ π) (j.lineMap (C.weight ^ a)) := by omega
    have hlt := mul_lt_mul_of_pos_right hba' hpos
    have hle' := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg a)
    have hle'' := mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg b)
    apply hlt.not_ge
    exact hle'.trans (by convert hle'' using 1 <;> ring)
  rw [one_mul, div_eq_mul_inv]
  rw [div_eq_mul_inv] at he
  exact ((C.detLine.pow a).mul (.refl _)).eff_iff.mpr he

/-- An upper bound for the source uses only the extra rows. No map from
a bundle downstairs or lower bound on the source rank is needed. -/
theorem Grading.rank_le_extra_rows (C : Grading M V) {n r : ℕ} (hm : M.VBOfRank n)
    (g : Fin r → C.source.Hom (1 : Z.Line).toMod)
    (hi : Function.Injective (C.contraction.prod (ModSh.Hom.pi g) (genericPoint Z))) :
    C.rank ≤ n + r := by
  let : Field (Z.𝒪 (genericPoint Z)) := inferInstanceAs (Field Z.Fn)
  have h1 : (1 : Z.Line).toMod.VBOfRank 1 :=
    ModSh.vbOfRank_of_freeAt (fun y => (1 : Z.Line).freeAt y) (by simp)
  have hr : (ModSh.pi (fun _ : Fin r => (1 : Z.Line).toMod)).VBOfRank r := by
    simpa using (ModSh.VBOfRank.pi (fun _ : Fin r => h1))
  have ht := hm.prod hr
  let := (ht.vb (genericPoint Z)).finite
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [C.vb.finrank (genericPoint Z), ht.finrank (genericPoint Z)] at h

end Higgs

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}

/-- The row count bounds the ranks. No kernel data, determinant sections,
or rank tests are included among the assumptions. -/
theorem RankSections.of_slice_growth
    (data : ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
    ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (c r : F → ℕ),
      Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
        ∃ (i : F) (V : ModSh.{0,0,0} Z.X.𝒪)
          (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) V),
          Big (K i) ∧ (K i).GloballyGenerated ∧ 0 < c i ∧ C.Reduced ∧
          Higgs.SliceGrowth Z.π C.weight (μ.hom.lineMap (K i)) (c i) ∧
          (∃ g : Fin (r i) → C.source.Hom (1 : Z.X.Line).toMod,
            Function.Injective (C.contraction.prod (ModSh.Hom.pi g) (genericPoint Z.X))) ∧
          (∃ x : Z.X.pt ℂ, C.DetectsAt x)) : RankSections B hf h := by
  intro Y hsm hp hi j hj hd ι hι I hs he
  obtain ⟨F,hF,K,c,r,q⟩ := data Y j hd ι I hs he
  obtain ⟨d,hd'⟩ := (eventually_all.mpr (fun i => eventually_ge_atTop (r i))).exists
  refine ⟨F,hF,K,fun i _ => c i,2 * (dim Y.X + d),?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,V,C,hbig,hk,hl,hred,hg,⟨g,hi'⟩,hx⟩ := q A ρ Z w μ hr hc pb hdim P
  have hm := (Higgs.sncn_of_dim P.crossings).logCot
  rw [hdim] at hm
  have hrank := C.rank_le_extra_rows hm g hi'
  obtain ⟨hb,hN⟩ := hred.bounds
  refine ⟨i,V,C,hbig,hb,hN.trans ?_,.of_slice_growth hl (hk.pull μ.hom) hg,hx,
    Or.inr (Or.inr (Or.inl (Higgs.DualGenerated.of_extra_rows C.contraction C.vb g hi')))⟩
  exact Nat.mul_le_mul_left _ (hrank.trans (Nat.add_le_add_left (hd' i) _))

end Positive.Active
#print axioms Positive.Active.Higgs.Grading.TwistedSections.of_slice_growth
#print axioms Positive.Active.RankSections.of_slice_growth
end

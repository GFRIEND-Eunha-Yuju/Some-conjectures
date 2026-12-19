import ModelEstimate

/-! # Uniform Higgs exponents before choosing the cover (§4.3)

A model may use its own positive numerator and denominator, and may choose
among finitely many big lines on the base. Only the ratios of exponents
need to be bounded. We first clear denominators in the approximation cone,
then change polarization on the base. The chosen exponent is independent
of the cover, compactified model, splitting and grading.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Filter
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection

section Powers
variable {X : Scheme.{0}} {W K H : X.Line} {a b l m : ℕ}

/-- Absorb the root into the free perturbation exponent. -/
theorem Approximable.of_pos_pow (h : Approximable (W ^ b)) (hb : 0 < b) :
    Approximable W := by
  intro A hA s
  obtain ⟨t, ht, he⟩ := h A hA s
  refine ⟨b * t, ht.trans_le (Nat.le_mul_of_pos_left t hb), ?_⟩
  rw [pow_mul, pow_right_comm W s b]
  exact he

variable [IsIntegral X]

/-- Positivity of the weight follows from the comparison, even when the
numerator is larger than the final exponent. No divisibility is required. -/
theorem Approximable.clear_slope (h : Approximable (W ^ a / K ^ b))
    (hk : Approximable K) (ha : 0 < a) (hb : 0 < b) (hs : a ≤ l * b) :
    Approximable (W ^ l / K) := by
  have hwa := Higgs.approx_mul h (Higgs.approx_pow hk b)
  rw [div_mul_cancel] at hwa
  have hw := hwa.of_pos_pow ha
  have htop := Higgs.approx_mul (Higgs.approx_pow hw (l * b - a)) h
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hs, pow_mul, ← div_pow] at htop
  exact htop.of_pos_pow hb

/-- Change the line in the denominator, keeping the same grading and all
its pointwise or minor tests. -/
theorem Higgs.ModelTest.rescale {π : X ⟶ Sp ℂ} {D : Set X} {n : ℕ}
    (h : Higgs.ModelTest π D (K ^ b) a n) (hk : Approximable K)
    (ha : 0 < a) (hb : 0 < b) (hs : a ≤ l * b)
    (he : Approximable (K ^ m / H)) : Higgs.ModelTest π D H (l * m) n := by
  obtain ⟨E, C, hw, ht⟩ := h
  refine ⟨E, C, ?_, ht⟩
  have hu := Higgs.approx_mul (Higgs.approx_pow (hw.clear_slope hk ha hb hs) m) he
  rw [div_pow, div_mul_div_cancel, ← pow_mul] at hu
  exact hu

variable [CompactSpace X] [QuasiSeparatedSpace X] {T : X.Line} {d : ℕ}

/-- A single, arbitrary error line is harmless along an unbounded sequence.
We spend a power of the big perturbation on that line, then clear the
remaining fraction by taking the `n`-th power of the desired test. -/
theorem Approximable.of_cofinal_twist
    (h : ∀ r : ℕ, ∃ n : ℕ, r ≤ n ∧ Approximable (T * W ^ n)) : Approximable W := by
  intro A hA s
  obtain ⟨k,_,he⟩ := hA.exists_eff_div T
  obtain ⟨n,hn,ht⟩ := h (k * (s * 2) + 1)
  have hu := Higgs.approx_mul (approximable_of_qEff he.qEff) ht
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_right_comm, mul_div_cancel_right] at hu
  have hp := hu.big_mul_pow (hA.pow (show 0 < n - k * (s * 2) by omega)) (s * 2)
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega),
    pow_right_comm W n (s * 2), ← mul_pow, pow_mul W s 2] at hp
  exact ⟨2, by decide, hp.qEff.of_pow (by omega)⟩

/-- The additive error `d` and the twist `T` can be arbitrarily large and
model dependent. Neither affects the limiting exponent. The numerators
need only be positive. Bigness of `K` recovers positivity of `W`. -/
theorem Approximable.of_asymptotic_slope (hk : Big K)
    (h : ∀ r : ℕ, ∃ a b : ℕ, 0 < a ∧ r ≤ b ∧ a ≤ l * b + d ∧
      QEff (T * W ^ a / K ^ b)) : Approximable (W ^ l / K) := by
  have hw : Approximable W := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hk.eventually_eff_div T)
    obtain ⟨a,b,ha,hb,_,hq⟩ := h m
    have hwa := hq.mul (hm b hb).qEff
    rw [div_mul_div_cancel, mul_div_cancel_left] at hwa
    exact approximable_of_qEff (hwa.of_pow ha)
  apply Approximable.of_cofinal_twist (T := T * W ^ d)
  intro r
  obtain ⟨a,b,_,hb,hab,hq⟩ := h r
  refine ⟨b,hb,?_⟩
  have hu := Higgs.approx_mul (Higgs.approx_pow hw (l*b+d-a)) (approximable_of_qEff hq)
  rw [← mul_div_assoc, mul_left_comm, ← pow_add, Nat.sub_add_cancel hab,
    add_comm (l*b), pow_add, pow_mul, ← mul_assoc, mul_div_assoc, ← div_pow] at hu
  exact hu
end Powers

namespace Higgs

namespace Grading
variable {Z : Scheme.{0}} [IsIntegral Z] {M V : ModSh.{0,0,0} Z.𝒪}

/-- Ranks in the two parity classes of the string of Hodge pieces. Include
the terminal dual rank once. -/
def parityRanks {V : ModSh.{0,0,0} Z.𝒪} : Grading M V → ℕ × ℕ
  | .last a => (a.p, a.q)
  | .cons a t => (a.p + t.parityRanks.2, t.parityRanks.1)

/-- The bundle of functionals at a nonterminal arrow has rank bounded by
the next piece. In particular the usual duals satisfy this condition. -/
def boundedDuals {V : ModSh.{0,0,0} Z.𝒪} : Grading M V → Prop
  | .last _ => True
  | .cons a t => a.q ≤ t.parityRanks.1 ∧ t.boundedDuals

/-- A more precise version tracks the two colours of the chain separately.
The sum of the adjacent products is at most the complete bipartite sum. -/
theorem rank_le_parity (C : Grading M V) (h : C.boundedDuals) :
    C.rank ≤ C.parityRanks.1 * C.parityRanks.2 := by
  induction C with
  | last a => exact le_of_eq (Nat.mul_comm a.q a.p)
  | cons a t ih =>
    change a.q ≤ t.parityRanks.1 ∧ t.boundedDuals at h
    change a.q * a.p + t.rank ≤ (a.p + t.parityRanks.2) * t.parityRanks.1
    rw [Nat.add_mul, Nat.mul_comm a.p, Nat.mul_comm t.parityRanks.2]
    exact Nat.add_le_add (Nat.mul_le_mul_right a.p h.1) (ih h.2)

/-- Length-independent bound for a fixed total rank, including zero pieces. -/
theorem rank_le_quarter_square (C : Grading M V) {R : ℕ} (h : C.boundedDuals)
    (hr : C.parityRanks.1 + C.parityRanks.2 ≤ R) : C.rank ≤ R ^ 2 / 4 := by
  apply (C.rank_le_parity h).trans
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  apply le_trans _ (Nat.pow_le_pow_left hr 2)
  generalize C.parityRanks.1 = u, C.parityRanks.2 = v
  have hsq : (u : ℤ) * v * 4 ≤ (u + (v : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  exact_mod_cast hsq

/-- Actual maps into powers of the determinant of the contraction source.
The twist and additive error are fixed only after choosing the model. -/
def TwistedSections (C : Grading M V) (K : Z.Line) (l : ℕ) : Prop :=
  ∃ (T : Z.Line) (d : ℕ), ∀ r : ℕ, ∃ a b : ℕ,
    0 < a ∧ r ≤ b ∧ a ≤ l * b + d ∧
    ∃ φ : (K ^ b).toMod.Hom (T * C.source.detLine ^ a).toMod, φ ≠ 0

/-- Pass from sections on the determinant to the product of Hodge weights. -/
theorem TwistedSections.weight [CompactSpace Z] [QuasiSeparatedSpace Z]
    {C : Grading M V} {K : Z.Line} {l : ℕ} (hs : C.TwistedSections K l) (hk : Big K) :
    Approximable (C.weight ^ l / K) := by
  obtain ⟨T,d,h⟩ := hs
  apply Approximable.of_asymptotic_slope (T := T) (d := d) hk
  intro r
  obtain ⟨a,b,ha,hb,hab,φ,hφ⟩ := h r
  refine ⟨a,b,ha,hb,hab,?_⟩
  have he := (LogDifferential.eff_of_hom φ hφ).qEff
  have e := (LineBundle.Isomorphic.refl T).mul (C.detLine.pow a)
  rw [div_eq_mul_inv] at he ⊢
  exact (e.mul (.refl _)).qEff_iff.mp he

end Grading

/-- The source rank bound can discharge the entire kernel test. For larger
ranks it is enough to supply global functions on the kernel separating its
generic fibre, or one functional on its top exterior power. -/
theorem ModelTest.of_twisted_sections {Z : Scheme.{0}} [IsIntegral Z]
    [CompactSpace Z] [QuasiSeparatedSpace Z] {π : Z ⟶ Sp ℂ} {D : Set Z}
    {V : ModSh.{0,0,0} Z.𝒪} (C : Grading (logCotangent π D) V)
    {K : Z.Line} {l n : ℕ} (hk : Big K) (hs : C.TwistedSections K l)
    (hp : ∃ x : Z.pt ℂ, C.DetectsAt x)
    (hker : C.rank ≤ n ∨ DualGenerated C.contraction.ker.mod ∨
      ∃ g : (C.contraction.ker.mod.exterior (C.rank-n)).Hom Z.𝒪.self, g ≠ 0) :
    ModelTest π D K l n := by
  refine ⟨V,C,hs.weight hk,Or.inr ⟨hp,?_⟩⟩
  rcases hker with hr | hg | ⟨g,hg⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hg.lineSeparated)
  · right; right
    intro A hA s _
    exact ⟨s,le_rfl,1,by simpa using hA.qEff,g,hg⟩


/-- A finite family needs no assumed common polarization or comparison
exponent. The output works with any prescribed line `H`, e.g. an ample one. -/
theorem uniform_power {Y : SchFT ℂ} [IsIntegral Y.X] [IsProjective Y.π]
    {I : Type} [Finite I] (K : I → Y.X.Line) (hK : ∀ i, Big (K i)) (H : Y.X.Line) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, Eff (K i ^ m / H) := by
  have : IsProper Y.π := IsProjective.isProper Y.π
  exact ((eventually_gt_atTop 0).and (eventually_all.mpr
    (fun i => (hK i).eventually_eff_div H))).exists

/-- Quantify over the diagrams of `ModelTests`. Dominance and the equality
of dimensions are consequences of the common étale open, made available
to the geometric tests. -/
def OnModels {O Y : SchFT ℂ} (j : O ⟶ Y)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (T : ∀ (Z : SchFT ℂ) [IsIntegral Z.X] (_μ : Z ⟶ Y), Set Z.X → Prop) : Prop :=
  ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
    (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
    DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
    ∀ [IsDominant μ.hom], dim Z.X = dim Y.X →
    ∀ P : Split μ (Set.range j.hom)ᶜ test, T Z μ P.divisor

end Higgs

variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}

/-- Uniformize the full disjunction of `ModelTest`. The family, big lines
and slope bounds are chosen on the base. Each model can choose its own
index and integers, with no bound on either integer separately. Only the
lines actually selected have to be big. -/
theorem ModelTests.of_bounded_slopes
    (data : ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
    ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (c : F → ℕ),
      Higgs.OnModels j (AtlasArc B hf h j) fun _Z _ μ D =>
        ∃ (i : F) (a b : ℕ), Big (K i) ∧ 0 < a ∧ 0 < b ∧ a ≤ c i * b ∧
          Higgs.ModelTest (μ.hom ≫ Y.π) D (μ.hom.lineMap (K i) ^ b) a (dim Y.X)) :
    ModelTests B hf h := by
  intro Y hsm hp hi j hj hd ι hι I hs he
  obtain ⟨F,hF,K,c,q⟩ := data Y j hd ι I hs he
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple Y.π
  obtain ⟨m,hm,hmK⟩ := Higgs.uniform_power (Y := Y) (fun i : {i // Big (K i)} => K i.val)
    (fun i => i.property) H
  obtain ⟨l,hl,hlc⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_all.mpr (fun i => eventually_ge_atTop (c i)))).exists
  refine ⟨H,l*m,hH.big,Nat.mul_pos hl hm,?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb P
  have hu := etale_point_of_common_open (𝟙 A) w ρ j μ (by rw [Category.id_comp,hc])
  have := dominant_of_etale_point hu
  have hdim := Higgs.dim_of_etale_point μ hu
  obtain ⟨i,a,b,hK,ha,hb,hab,t⟩ := q A ρ Z w μ hr hc pb hdim P
  have hcomp := (hmK ⟨i,hK⟩).qEff.pull μ.hom
  rw [map_div, map_pow] at hcomp
  rw [hdim]
  exact t.rescale (approximable_of_qEff (hK.qEff.pull μ.hom)) ha hb
    (hab.trans (Nat.mul_le_mul_right b (hlc i))) (approximable_of_qEff hcomp)

/-- Input formulated entirely in terms of ranks, pointwise detection and
sections. A finite palette of lines and a slope function are allowed to
depend on the compactification. No monotonicity of `c` is necessary.
The model chooses the index and its own sequence of determinant maps. -/
def RankSections (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
  ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (c : F → ℕ → ℕ) (N : ℕ),
    Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
      ∃ (i : F) (V : ModSh.{0,0,0} Z.X.𝒪) (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) V),
        Big (K i) ∧ C.boundedDuals ∧ C.parityRanks.1 + C.parityRanks.2 ≤ N ∧
        C.TwistedSections (μ.hom.lineMap (K i)) (c i C.rank) ∧
        (∃ x : Z.X.pt ℂ, C.DetectsAt x) ∧
        (N ^ 2 / 4 ≤ dim Y.X ∨ C.rank ≤ dim Y.X ∨ Higgs.DualGenerated C.contraction.ker.mod ∨
          ∃ g : (C.contraction.ker.mod.exterior (C.rank - dim Y.X)).Hom Z.X.𝒪.self, g ≠ 0)

/-- First bound the index of `c` via parity ranks. Then use the étale
open to pull back bigness, absorb the model-dependent twists, and apply
uniformization to the finite product of the index set with the rank range. -/
theorem ModelTests.of_rank_sections (data : RankSections B hf h) : ModelTests B hf h := by
  apply ModelTests.of_bounded_slopes
  intro Y hsm hp hi j hj hd ι hι I hs he
  obtain ⟨F,hF,K,c,N,q⟩ := data Y j hd ι I hs he
  let G := F × Fin (N ^ 2 / 4 + 1)
  refine ⟨G,inferInstance,fun u => K u.1,fun u => c u.1 u.2.val + 1,?_⟩
  intro A hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,V,C,hK,hdual,htot,hsec,hpt,hker⟩ := q A ρ Z w μ hr hc pb hdim P
  have hR := C.rank_le_quarter_square hdual htot
  have hu := etale_point_of_common_open (𝟙 A) w ρ j μ (by rw [Category.id_comp,hc])
  have : IsProper Z.π := IsProjective.isProper Z.π
  have : IsProper Y.π := IsProjective.isProper Y.π
  have hb : Big (μ.hom.lineMap (K i)) := by
    apply hK.pull_algebraic μ.hom
    let := μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point hu
    exact Algebra.IsAlgebraic.of_finite _ _
  let u : G := ⟨i,⟨C.rank,Nat.lt_succ_of_le hR⟩⟩
  refine ⟨u,c i C.rank + 1,1,hK,Nat.succ_pos _,Nat.one_pos,by simp [u],?_⟩
  rw [pow_one]
  apply Higgs.ModelTest.of_twisted_sections C hb _ hpt
  · rcases hker with hn | ht
    · exact Or.inl (hR.trans hn)
    · exact ht
  · obtain ⟨T,d,t⟩ := hsec
    refine ⟨T,d,fun r => ?_⟩
    obtain ⟨a,b,ha,hb,hab,φ,hφ⟩ := t r
    exact ⟨a,b,ha,hb,hab.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right b (Nat.le_succ _)) d),φ,hφ⟩

/-- Feed the resulting uniform exponent into the original atlas comparison
used before the boundary depth and the finite image are chosen. -/
theorem RankSections.atlasBound [IrreducibleSpace O.X] (hd : 0 < topologicalKrullDim O.X)
    (data : RankSections B hf h) : AtlasBound B hf h :=
  (ModelTests.graded hd (ModelTests.of_rank_sections data)).bound

end Positive.Active
#print axioms Positive.Active.Approximable.of_asymptotic_slope
#print axioms Positive.Active.Higgs.Grading.rank_le_quarter_square
#print axioms Positive.Active.ModelTests.of_bounded_slopes
#print axioms Positive.Active.ModelTests.of_rank_sections
#print axioms Positive.Active.RankSections.atlasBound
end

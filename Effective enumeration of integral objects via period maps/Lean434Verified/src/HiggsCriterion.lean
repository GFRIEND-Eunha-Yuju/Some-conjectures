import ActiveCriterion
import HiggsForms

/-! # Higgs data on the active part of every relative compactification

The graded pieces may depend on the model and its active divisor. The line on
the base and its comparison exponent are fixed throughout. The rank tests use
the generic stalk. In the rectangular case local freeness is needed, but no
ranks of the image or kernel have to be specified.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume Filter Topology
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace Higgs
variable {X : Scheme.{0}} [IsIntegral X] {E F G M : ModSh.{0,0,0} X.𝒪}
    {p q n l : ℕ} {π : X ⟶ Sp ℂ} {D : Set X} {L : X.Line}
local notation "η" => genericPoint X

/-- The generic rank determines the rank on every local trivialization. -/
theorem rank_of_vb (h : M.VB) : M.VBOfRank (Module.finrank (X.𝒪 η) (M η)) := by
  intro x
  obtain ⟨ι,hι,hx⟩ := h x
  have hg : M.FreeAt η ι := by
    obtain ⟨U,hU,hu⟩ := hx
    obtain ⟨V,hv,hop,hxv⟩ := mem_nhds_iff.mp hU
    exact ⟨U,mem_of_superset (hop.mem_nhds ((genericPoint_specializes x).mem_open hop hxv)) hv,hu⟩
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := Fintype.ofFinite ι
  exact hx.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis hg.exists_basis.some).symm)

/-- Generic rank-nullity for the actual sheaf kernel and image. -/
theorem ranks_of_surjective (u : E.Hom M) (hE : E.VBOfRank p) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) (hk : u.ker.mod.VB) (hi : u.range.mod.VB) :
    ∃ r, u.ker.mod.VBOfRank r ∧ u.range.mod.VBOfRank n ∧ r + n = p := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  have e := LinearEquiv.ofBijective (u.range.subtype η)
    ⟨u.range.subtype_injective η, fun y => ⟨⟨y,hs y⟩,rfl⟩⟩
  have he : Module.finrank (X.𝒪 η) (u.range.mod η) = n := e.finrank_eq.trans (hM.finrank η)
  refine ⟨_,rank_of_vb hk,he ▸ rank_of_vb hi,?_⟩
  rw [← he,add_comm,← hE.finrank η]
  exact (u η).finrank_range_add_finrank_ker

/-- One numerical inequality suffices for full dimension once generic
surjectivity is known. -/
theorem rank_eq_of_surjective (u : E.Hom M) (hE : E.VBOfRank p) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) (hle : p ≤ n) : n = p := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  apply Nat.le_antisymm _ hle
  rw [← hM.finrank η,← hE.finrank η]
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- A separating pairing and infinitesimal injectivity at the generic point. -/
structure TangentData (θ : E.Hom (F.tensor M)) (ev : G.Pairing F X.𝒪.self) : Prop where
  sep : ∀ a b : F η, (∀ g : G η, ev η g a = ev η g b) → a = b
  inj : Function.Injective (tangent θ η)

/-- The infinitesimal pairing is symmetric in the two source vectors. -/
structure SymmetricData (θ : E.Hom (F.tensor M)) (ev : E.Pairing F X.𝒪.self) : Prop
    extends TangentData θ ev where
  symm : ∀ d (a b : E η), ev η a (tangent θ η d b) = ev η b (tangent θ η d a)

theorem TangentData.surjective {θ : E.Hom (F.tensor M)} {ev : G.Pairing F X.𝒪.self}
    (h : TangentData θ ev) : Function.Surjective (ks θ ev η) :=
  surjective_ks_of_tangent θ ev h.sep h.inj

/-- The complementary alternating summand accounts for all the forced
relations of a symmetric pairing in the full-dimensional case. -/
theorem SymmetricData.rank {θ : E.Hom (F.tensor (logCotangent π D))}
    {ev : E.Pairing F X.𝒪.self} (h : SymmetricData θ ev) (hn : SNCN π D n)
    (hE : E.VBOfRank p) (hd : p*p ≤ n + p.choose 2) : n + p.choose 2 = p*p := by
  have h₂ : IsUnit (2 : X.Fn) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : ℂ))).map π.spFn
  exact rank_eq_of_surjective ((ks θ ev).prod (alt E)) (hE.tensor hE)
    (hn.logCot.prod (hE.exterior 2)) (surjective_prod_alt _ h₂ h.surjective
      (symmetric_ks_of_tangent θ ev h.symm)) hd

/-- Four tests for an individual model. The line tests concern the graded
pieces, their alternating square and the kernel of the contraction. -/
inductive Criterion (π : X ⟶ Sp ℂ) (D : Set X) (L : X.Line) (l n : ℕ) : Prop where
  | rectangular {G E F : ModSh.{0,0,0} X.𝒪} {q p : ℕ}
      (hG : G.VBOfRank q) (hE : E.VBOfRank p)
      (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
      (hs : Function.Surjective (ks θ ev η))
      (hk : (ks θ ev).ker.mod.VB) (hi : (ks θ ev).range.mod.VB)
      (ha : Approximable ((G.detLine ^ p * E.detLine ^ q) ^ l / L))
      (hb : Approximable (ks θ ev).ker.mod.detLine⁻¹)
  | tangent {G E F : ModSh.{0,0,0} X.𝒪} {q p : ℕ}
      (hG : G.VBOfRank q) (hE : E.VBOfRank p) (hd : q*p ≤ n)
      (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
      (ht : TangentData θ ev)
      (ha : Approximable ((G.detLine ^ p * E.detLine ^ q) ^ l / L))
  | symmetric {E F : ModSh.{0,0,0} X.𝒪} {p : ℕ}
      (hE : E.VBOfRank p) (hd : p*p ≤ n + p.choose 2)
      (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
      (ht : SymmetricData θ ev)
      (ha : Approximable ((E.detLine ^ (p+p) / (E.exterior 2).detLine) ^ l / L))
  | symmetricTwo {E F : ModSh.{0,0,0} X.𝒪}
      (hE : E.VBOfRank 2) (hd : 3 ≤ n)
      (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
      (ht : SymmetricData θ ev) (ha : Approximable (E.detLine ^ (3*l) / L))

/-- Pass from the Higgs data to the logarithmic determinant on this model. -/
theorem Criterion.determinant (h : Criterion π D L l n) (hn : SNCN π D n) :
    Approximable (logCanonical π D ^ l / L) := by
  cases h with
  | rectangular hG hE θ ev hs hk hi ha hb =>
    obtain ⟨_,hk',hi',hr⟩ := ranks_of_surjective (ks θ ev) (hG.tensor hE) hn.logCot hs hk hi
    exact approximable_ks hn hG hE θ ev hk' hi' hr ha hb
  | tangent hG hE hd θ ev ht ha =>
    have hr := rank_eq_of_surjective (ks θ ev) (hG.tensor hE) hn.logCot ht.surjective hd
    rw [hr] at hn
    exact transfer (eff_of_tangent hn hG hE θ ev ht.sep ht.inj) ha
  | symmetric hE hd θ ev ht ha =>
    have hd' := ht.rank hn hE hd
    have hh := approximable_of_symmetric_tangent hn hE hd' θ ev ht.sep ht.inj ht.symm l
    simpa only [div_mul_div_cancel] using approx_mul hh ha
  | symmetricTwo hE hd θ ev ht ha =>
    have hr := ht.rank hn hE (show 2*2 ≤ n + (2:ℕ).choose 2 by
      rw [show (2:ℕ).choose 2 = 1 from rfl]
      omega)
    change n + 1 = 4 at hr
    rw [show n = 3 by omega] at hn
    rw [pow_mul] at ha
    exact transfer (eff_of_symmetric_tangent_two hn hE θ ev ht.sep ht.inj ht.symm) ha

/-- A comparison of smaller Hodge weights suffices for both tensor cases.
The weight comparison may come from a map between positive powers. -/
theorem tensor_weights {A B : X.Line} (ha : Approximable A) (hb : Approximable B)
    {a b : ℕ} (h₁ : a ≤ p*l) (h₂ : b ≤ q*l) (h : QEff ((A ^ a * B ^ b) / L)) :
    Approximable ((A ^ p * B ^ q) ^ l / L) := by
  have ht := approx_mul (approx_mul (approx_pow ha (p*l-a)) (approx_pow hb (q*l-b)))
    (approximable_of_qEff h)
  rw [← mul_div_assoc, mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel h₁,
    Nat.sub_add_cancel h₂, pow_mul, pow_mul, ← mul_pow] at ht
  exact ht

section Pullback
variable {Y : Scheme.{0}} (μ : X ⟶ Y) [IsDominant μ] {H B : Y.Line}

/-- Move a check on the base to a graded line upstairs, up to isomorphism. -/
theorem weights_pull (e : L.Isomorphic (μ.lineMap B)) (hb : QEff (B ^ l / H)) :
    Approximable (L ^ l / μ.lineMap H) := by
  have ht := hb.pull μ
  rw [map_div,map_pow,div_eq_mul_inv] at ht
  rw [div_eq_mul_inv]
  exact approximable_of_qEff (((e.pow l).mul (.refl _)).qEff_iff.mpr ht)

/-- For actual pullbacks the two determinant identifications are canonical. -/
theorem tensor_weights_pull {U V : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank q) (hv : V.VBOfRank p)
    (hb : QEff ((U.detLine ^ p * V.detLine ^ q) ^ l / H)) :
    Approximable (((μ.map𝒪.pullMod U).detLine ^ p * (μ.map𝒪.pullMod V).detLine ^ q) ^ l
      / μ.lineMap H) := by
  refine weights_pull μ ?_ hb
  rw [map_mul,map_pow,map_pow]
  exact ((hu.detLine_pull μ).pow p).mul ((hv.detLine_pull μ).pow q)

omit [IsDominant μ] [IsIntegral X] in
/-- Exterior powers commute with base change of vector bundles. We check
this on the exterior bases of the stalks, with no global frames. -/
theorem exterior_base_change {U : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank p)
    {u : ModSh.Map μ.map𝒪 U E} (h : u.IsBC) (r : ℕ) : (u.exterior r).IsBC := by
  intro x
  obtain ⟨b⟩ := hu.exists_basis (μ x)
  refine IsBC.of_basis (Wedge.basis r b) (Wedge.basis r ((h x).basis b)) _ (fun s => ?_)
  rw [Wedge.basis_apply, Wedge.basis_apply, ModSh.Map.exterior_wedge]
  apply congrArg (Wedge.wedge _ _)
  funext i
  exact ((h x).basis_apply b _).symm

/-- Both determinants in the symmetric test commute with pullback. This
also applies when the comparison with the base is a base-change map. -/
theorem symmetric_weights_pull {U : ModSh.{0,0,0} Y.𝒪} (hu : U.VBOfRank p)
    {u : ModSh.Map μ.map𝒪 U E} (h : u.IsBC)
    (hb : QEff ((U.detLine ^ (p+p) / (U.exterior 2).detLine) ^ l / H)) :
    Approximable ((E.detLine ^ (p+p) / (E.exterior 2).detLine) ^ l / μ.lineMap H) := by
  refine weights_pull μ ?_ hb
  rw [map_div, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  exact ((h.detLine hu).pow _).mul
    ((exterior_base_change μ hu h 2).detLine (hu.exterior 2)).inv

/-- In rank two the line can be the Hodge determinant itself. A section of
some positive power downstairs suffices for every positive exponent. -/
theorem Criterion.symmetricTwo_of_hodge (hE : E.VBOfRank 2) (hd : 3 ≤ n)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    (ht : SymmetricData θ ev) (e : E.detLine.Isomorphic (μ.lineMap H))
    (hH : QEff H) (hl : 0 < l) : Criterion π D (μ.lineMap H) l n := by
  refine .symmetricTwo hE hd θ ev ht (weights_pull μ e ?_)
  rw [show 3*l = (3*l-1) + 1 by omega, pow_succ, mul_div_cancel_right]
  exact hH.pow _
end Pullback

/-- On a smooth integral model there is no separate pointwise rank condition. -/
theorem sncn_of_dim (h : SNC π D) : SNCN π D (dim X) := by
  have := h.smooth
  refine ⟨h,h.smooth,fun x => ?_⟩
  unfold dim
  rw [← π.rdim_eq_dim x]
  simp
end Higgs

variable {O A Y Z : SchFT ℂ} {j : O ⟶ Y} {ρ : A ⟶ O}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    {H : Y.X.Line} {l : ℕ}

/-- On each relative compactification and each active divisor, choose one
of the four geometric tests. No common choice of graded bundles is required. -/
def HiggsFor (j : O ⟶ Y) (ρ : A ⟶ O)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (H : Y.X.Line) (l : ℕ) : Prop :=
  ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
    DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
      ∀ P : Split μ (Set.range j.hom)ᶜ test,
        Higgs.Criterion (μ.hom ≫ Y.π) P.divisor (μ.hom.lineMap H) l (dim Z.X)

/-- The determinant tests supply the comparison used by `local_cover_of_test`. -/
theorem comparison_of_higgs (h : HiggsFor j ρ test H l) : ComparisonFor j ρ test H l := by
  intro Z hz hsm hp w hw μ hμ hd hc hb P
  exact (h Z w μ hd hc hb P).determinant (Higgs.sncn_of_dim P.crossings)

/-- A single étale point identifies the model dimension with that of the base. -/
theorem Higgs.dim_of_etale_point [IsIntegral Y.X] [Smooth Y.π] [IsIntegral Z.X] [Smooth Z.π]
    (μ : Z ⟶ Y) (he : ∃ x, μ.hom.EtaleAt x) : dim Z.X = dim Y.X := by
  obtain ⟨x,hx⟩ := he
  unfold dim
  rw [← Z.π.rdim_eq_dim x,← Y.π.rdim_eq_dim (μ.hom x),← μ.over,
    hx.smoothAt.rdim_comp (Y.π.smoothAt _),hx.rdim,zero_add]

/-- In the étale-cover application check all numerical inequalities on the
base. Dominance for pulling back sections is automatic on every model. -/
theorem HiggsFor.of_etale [IsIntegral Y.X] [Smooth Y.π] [IsOpenImmersion j.hom] [Etale ρ.hom]
    (h : ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
      (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
      DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
        ∀ [IsDominant μ.hom] (P : Split μ (Set.range j.hom)ᶜ test),
          Higgs.Criterion (μ.hom ≫ Y.π) P.divisor (μ.hom.lineMap H) l (dim Y.X)) :
    HiggsFor j ρ test H l := by
  intro Z hz hsm hp w hw μ hμ hd hc hb P
  have := hd.nonempty
  have he := etale_point_of_common_open (𝟙 A) w ρ j μ (by rw [Category.id_comp,hc])
  have := dominant_of_etale_point he
  rw [Higgs.dim_of_etale_point μ he]
  exact h Z w μ hd hc hb P

#print axioms Higgs.rank_of_vb
#print axioms Higgs.ranks_of_surjective
#print axioms Higgs.rank_eq_of_surjective
#print axioms Higgs.TangentData.surjective
#print axioms Higgs.SymmetricData.rank
#print axioms Higgs.Criterion.determinant
#print axioms Higgs.tensor_weights
#print axioms Higgs.weights_pull
#print axioms Higgs.tensor_weights_pull
#print axioms Higgs.exterior_base_change
#print axioms Higgs.symmetric_weights_pull
#print axioms Higgs.Criterion.symmetricTwo_of_hodge
#print axioms Higgs.sncn_of_dim
#print axioms Higgs.dim_of_etale_point
#print axioms HiggsFor
#print axioms HiggsFor.of_etale
#print axioms comparison_of_higgs
end
end Positive.Active

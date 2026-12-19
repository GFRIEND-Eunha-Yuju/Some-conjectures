import TestLowEndpoint45

/-! # Arithmetic nodes and enumeration on charts of dimension at most two

The generic chart is over `K`; the test in `EnumeratesWithLift` sees its
complex base change. The chart bound is a promise, not an extra input code.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External NumberField ZeroJoin
open Positive Positive.Active Positive.PathGeneration
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

universe u v i
namespace Positive.Whole.ConnectedCurve
open Positive.Output PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open HypothesisCut

section Nodes
variable {S V Z : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {b : Sp K ⟶ S} {z : Z ⟶ Sp K} {α : Z ⟶ D.U}

/-- The closed immersion is relative to `b`; no hypothesis on the absolute
diagonal, on the action or on reducedness of the node is required. -/
theorem node_dim_le_two (hdim : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2)
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] :
    topologicalKrullDim Z ≤ 2 :=
  (pullback.lift z α e).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim

/-- Lift a chain from its most special point. This also works for empty
schemes, and needs neither finite type nor a relative dimension formula. -/
theorem dim_le_of_flat_surjective {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] [Surjective f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [Scheme.topologicalKrullDim_eq, Scheme.topologicalKrullDim_eq]
  refine iSup_le fun p ↦ ?_
  have lift : ∃ q : LTSeries X, q.length = p.length ∧ f q.last = p.last := by
    induction p using RelSeries.inductionOn' with
    | singleton y =>
      obtain ⟨x,hx⟩ := f.surjective y
      exact ⟨RelSeries.singleton _ x,rfl,hx⟩
    | snoc p y hy ih =>
      obtain ⟨q,hq,hl⟩ := ih
      have lt : f q.last < y := hl.symm ▸ hy
      obtain ⟨x,hx,rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp lt.le)
      have h : q.last < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hx)
        (fun h' ↦ lt.not_ge (f.continuous.specialization_monotone h'))
      exact ⟨q.snoc x h, by simp only [RelSeries.snoc_length,hq], by simp only [RelSeries.last_snoc]⟩
  obtain ⟨q,hq,_⟩ := lift
  exact hq ▸ le_iSup (fun r : LTSeries X ↦ (r.length : WithBot ℕ∞)) q

/-- Descend the actual complex chart bound to the source of `pullback.fst b p`. -/
theorem generic_surface_bound (b : Sp K ⟶ S) (p : V ⟶ S) (ρ : K →+* ℂ)
    (hd : topologicalKrullDim (pullback (Sp.map ρ ≫ b) p : Scheme.{0}) ≤ 2) :
    topologicalKrullDim (pullback b p : Scheme.{0}) ≤ 2 := by
  obtain ⟨_,hs,hf⟩ := field_fpqc ρ
  have : Surjective (Sp.map ρ) := hs
  have : Flat (Sp.map ρ) := hf
  let j := pullbackRightPullbackFstIso b p (Sp.map ρ)
  exact (dim_le_of_flat_surjective (pullback.snd (Sp.map ρ) (pullback.fst b p))).trans
    (j.hom.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hd)

/-- In the raw lift test the atlas is `RelativeDiagonal.R₀`, not `D` over `S`. -/
theorem node_dim_le_two_of_chart (ρ : K →+* ℂ)
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2)
    (e : z ≫ b = α ≫ D.p) [IsClosedImmersion (pullback.lift z α e)] :
    topologicalKrullDim Z ≤ 2 :=
  node_dim_le_two (generic_surface_bound b D.p ρ hd) e

end Nodes

section Patches
attribute [local instance] NormalModification.qc PlaceSheet.closed FinitePatch.inc
  FinitePatch.et FinitePatch.onto
variable {S Z : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K : IntermediateField ℚ ℂ} {b : Sp K ⟶ S}
  {ρ : K →+* ℂ} [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
  {L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b))}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {l : ℕ}

/-- The selected chart is open in the complex node and surjects étale
onto the quotient patch. Use the sheet's own closed immersion at this place. -/
theorem place_patch_dim_le_chart (P : PlaceSheet ρ L z α l) :
    topologicalKrullDim P.Q.O.X ≤ topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U := by
  let w := (P.Q.v.hom ≫ P.C.e.hom) ≫ P.N.O.ι.fromNormalization
  have : IsOpenImmersion w := by
    apply window_open_of_normalization
    rw [P.N.O.range_ι]
    rintro _ ⟨x,rfl⟩
    exact P.hQ (Set.mem_range_self x)
  exact (dim_le_of_flat_surjective P.Q.g.hom).trans
    (w.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (pullback.lift P.y (P.v ≫ α) P.ec).isClosedEmbedding.isInducing.topologicalKrullDim_le)
end Patches

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) (b : Sp K ⟶ (placeOpen K s).toScheme)

include T in
/-- At the promised place even the level-zero sheet contradicts persistent
separation. No assumption about the other embeddings is used. -/
theorem certificate_of_surface_chart (ρ : K →+* ℂ) [IsSFT (pullback.fst (Sp.map ρ ≫ b) D.p)]
    (L : RealLocalLift.{i} (RelativeDiagonal.J₀ D (Sp.map ρ ≫ b)))
    (hd : topologicalKrullDim (RelativeDiagonal.R₀ D (Sp.map ρ ≫ b)).U ≤ 2) :
    CertificateCondition D b := by
  by_contra bad
  obtain ⟨Z,z,α,e,hc,hr,ht,C,hC,hs,hZ,hσ⟩ := separation_of_failure T b ρ L bad
  obtain ⟨⟨P⟩,fail⟩ := (hσ ρ).2.2 L 0
  exact (fail P).2.1 (place_positive_low P ((place_patch_dim_le_chart P).trans hd))

/-- The original program and counter, with the dimension bound on the
object scheme of the very same complex chart as the real local lift. -/
theorem surface_lift_enumeration :
    ∃ g : PlaceRaw.Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      EnumeratesWithCertificates.{u,v} g ∧
      EnumeratesWithLift.{u,v,i} g (fun {D} {_} _ => topologicalKrullDim D.U ≤ 2) := by
  obtain ⟨g,hg,hc,he,_⟩ := node_sheet_enumeration.{u,v,i}
  refine ⟨g,hg,hc,he,?_⟩
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE lift
  obtain ⟨ρ,L,hd⟩ := lift
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  exact he c K rows d w k r v p q E unitCode invCode rep S h D F t U A B T hv H hq hE
    (certificate_of_surface_chart T h.generic ρ L hd)

#print axioms node_dim_le_two
#print axioms generic_surface_bound
#print axioms node_dim_le_two_of_chart
#print axioms place_patch_dim_le_chart
#print axioms certificate_of_surface_chart
#print axioms surface_lift_enumeration
end Positive.Whole.ConnectedCurve
end

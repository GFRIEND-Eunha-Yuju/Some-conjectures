import TestKlt56Germ

/-! # Finitely many integral coherent Euler tests for fibre monodromy -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover Positive.ResolutionAnalytic
open Positive.PathGeneration Positive.PathGeneration.AtlasReduction
open Positive.PathGeneration.LocalSystem Positive.ResolutionGerms
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1950000
namespace Positive.TheoremSix.Klt56
open KltDescent KltGerm KltTransport KltFibre KltTopology KltFibrePrime
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s₀ → Set (Fil V)}
open private card_one from SixKltFibrePrime

/-- Geometry only. No local lift, monodromy or action is a field. -/
structure Centre (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] (x : π.An s₀) where
  T : Scheme.{0}
  r : T ⟶ X
  finite : IsFinite r
  normal : nnNormal T
  integral : AlgebraicGeometry.IsIntegral T
  etale : Etale (r ∣_ π.smoothLocus)
  unram : ∀ z, Order.coheight z ≤ 1 → r.EtaleAt z
  above : Nonempty (r.An x.val)
  B : Scheme.{0}
  v : B ⟶ T
  proj : IsProjective v
  birat : Birat v
  smooth : Smooth (v ≫ r ≫ π)
  fibre : ∀ t : r.An x.val,
    let F := pullback v t.val.hom
    let f := ι F ≫ pullback.snd v t.val.hom
    ConnectedSpace ↥(red F) ∧ Function.Bijective ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom ∧
    (∃ (L : Type) (_ : Finite L) (D : L → B.IdealSheafData), (v ≫ r ≫ π).SNC D ∧
      (∀ j, IsIrreducible ((D j).support : Set B)) ∧
      ∀ y : B, v y = t.val.support ↔ ∃ j, y ∈ (D j).support)

def Centre.χ {x : π.An s₀} (C : Centre π x) (t : C.r.An x.val) : ℤ :=
  euler (ι (pullback C.v t.val.hom) ≫ pullback.snd C.v t.val.hom)

/-- Obtain a unit in the Euler ideal by vanishing on just one branch. -/
theorem Centre.unit_of_vanishing {x : π.An s₀} (C : Centre π x) (t : C.r.An x.val)
    (van : ∀ q : ℕ, 0 < q → Subsingleton ((red (pullback C.v t.val.hom)).𝒪.self.H q)) :
    (1 : ℤ) ∈ Ideal.span (range C.χ) := by
  have eq : C.χ t = 1 := euler_one _ (C.fibre t).2.1 van
  exact Ideal.subset_span ⟨t,eq⟩

private theorem select_centre (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (hx : x ∉ locus i π s₀) :
    ∃ C : Centre π x, ∀ (a : ↥(p.an hp.over ⁻¹' {x})) (l : ℕ), l.Prime →
      l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) →
        Ideal.span (range C.χ) ≤ Ideal.span ({(l : ℤ)} : Set ℤ) := by
  obtain ⟨T,r,fr,nt,it,et,ur,ab,B,v,pv,bv,sv,each⟩ := germ_primes hp hd hn h x hx
  let C : Centre π x := ⟨T,r,fr,nt,it,et,ur,ab,B,v,pv,bv,sv,fun t ↦
    ⟨(each t).1,(each t).2.1,(each t).2.2.1⟩⟩
  refine ⟨C,?_⟩
  intro a l pl div
  apply Ideal.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact Ideal.mem_span_singleton.mpr ((each t).2.2.2 a l pl div)

/-- All choices come before the numerical test. Only singular exceptional
control points need a test. A unit ideal is sufficient: no particular branch
is required to have Euler number one. -/
theorem finite_euler (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ (s : Finset (π.An s₀)) (C : ∀ j : ↥s, Centre π j.val),
      (∀ j : ↥s, j.val ∉ locus i π s₀ ∧ j.val.val.support ∉ π.smoothLocus) ∧
      ((∀ j : ↥s, (1 : ℤ) ∈ Ideal.span (range (C j).χ)) → ∀ y : π.An s₀,
        (∀ (b : ↥(p.an hp.over ⁻¹' {y})) (k : germImage h (p.an hp.over ⁻¹' {y}) b), k = 1) ∧
        HasLocalLift M period y) := by
  classical
  obtain ⟨U,s,mem,cov,sub⟩ := finite_control hp hd hn h
  let S := s.filter fun x ↦ x.val.support ∉ π.smoothLocus
  have out (j : ↥S) : j.val ∉ locus i π s₀ ∧ j.val.val.support ∉ π.smoothLocus :=
    ⟨(mem _ (Finset.mem_filter.mp j.property).1).1,(Finset.mem_filter.mp j.property).2⟩
  choose C test using fun j : ↥S ↦ select_centre hp hd hn h j.val (out j).1
  refine ⟨S,C,out,?_⟩
  intro good y
  suffices lift : HasLocalLift M period y from ⟨fun b ↦ trivial_of_localLift hp hd hn h b lift,lift⟩
  by_cases hy : y ∈ locus i π s₀
  · exact lift_vanishing hp hd hn h (loops_on_open hp hd hy)
  obtain ⟨x,hx,hyx⟩ := cov y hy
  obtain ⟨z,hz⟩ := (connected_of_normal hp hd hn x).nonempty
  let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨z,hz⟩
  have central : Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) = 1 := by
    by_cases hs : x.val.support ∈ π.smoothLocus
    · exact (card_one hp hd hn h x a).mpr
        (lift_vanishing hp hd hn h (Comparison50.smooth_fibre hp hd x hs).2)
    let j : ↥S := ⟨x,Finset.mem_filter.mpr ⟨hx,hs⟩⟩
    by_contra ne
    obtain ⟨l,pl,div⟩ := Nat.exists_prime_and_dvd ne
    have one : (l : ℤ) ∣ (1 : ℕ) := Ideal.mem_span_singleton.mp (test j a l pl div (good j))
    exact pl.not_dvd_one (Int.natCast_dvd_natCast.mp one)
  obtain ⟨w,hw⟩ := (connected_of_normal hp hd hn y).nonempty
  let b : ↥(p.an hp.over ⁻¹' {y}) := ⟨w,hw⟩
  obtain ⟨φ,inj⟩ := sub x y hyx b a
  apply (card_one hp hd hn h y b).mp
  have dvd := Subgroup.card_dvd_of_injective φ inj
  rw [central] at dvd
  exact Nat.eq_one_of_dvd_one dvd

#print axioms Centre.unit_of_vanishing
#print axioms finite_euler
end Positive.TheoremSix.Klt56

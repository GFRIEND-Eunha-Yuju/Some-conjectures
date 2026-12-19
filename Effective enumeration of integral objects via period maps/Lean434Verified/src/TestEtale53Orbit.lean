import TestEtale53Stabilizer

/-! # Descent along all branches of a finite orbit map

For a stabilizer take the least period of the lift germ. It divides every
primary-test exponent, hence is one. Non-stabilizers disappear after shrinking
both endpoints into one small neighbourhood. The chart need not be free.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
private theorem period_one (P : ℕ → Prop) (sub : ∀ n m, P n → (P (n + m) ↔ P m))
    (N : ℕ) (pos : 0 < N) (hN : P N)
    (primary : ∀ l : ℕ, l.Prime → ∀ k m : ℕ, N = l ^ k * m → P m) : P 1 := by
  classical
  have ex : ∃ n, 0 < n ∧ P n := ⟨N,pos,hN⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ P d := Nat.find_spec ex
  have dvd (n) (hn : P n) : d ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n = 0
      · rw [hz]; exact dvd_zero _
      have le : d ≤ n := Nat.find_min' ex ⟨Nat.pos_of_ne_zero hz,hn⟩
      have eq := Nat.add_sub_of_le le
      have hr : P (n - d) := (sub d (n - d) hd.2).mp (eq.symm ▸ hn)
      have div := ih (n - d) (Nat.sub_lt (Nat.pos_of_ne_zero hz) hd.1) hr
      exact eq ▸ (dvd_add (dvd_refl d) div)
  by_cases h : d = 1
  · exact h ▸ hd.2
  obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨k,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' l hl.ne_one
  exact (hm (ld.trans (dvd _ (primary l hl k m eq)))).elim

section Germs
variable {A E : Type} [TopologicalSpace A] (t : A)

private theorem stable (D : ℕ → C(A,A)) (fix : ∀ n, D n t = t)
    (add : ∀ n m a, D (n + m) a = D n (D m a)) (S : A → E) {R : Set A}
    (pres : ∀ n, MapsTo (D n) R R) {N : ℕ} (pos : 0 < N) (per : ∀ a, D N a = a)
    (primary : ∀ l : ℕ, l.Prime → ∀ k m : ℕ, N = l ^ k * m →
      ∀ᶠ a in 𝓝 t, a ∈ R → S a = S (D m a)) :
    ∀ᶠ a in 𝓝 t, a ∈ R → S a = S (D 1 a) := by
  let P (n : ℕ) := ∀ᶠ a in 𝓝 t, a ∈ R → S a = S (D n a)
  refine period_one P ?_ N pos (Eventually.of_forall fun a _ ↦ congrArg S (per a).symm) primary
  intro n m h
  have tend : Tendsto (D m) (𝓝 t) (𝓝 t) := by
    simpa only [fix] using (D m).continuous.tendsto t
  apply eventually_congr
  filter_upwards [tend.eventually h] with a ha
  apply forall_congr'
  intro ar
  rw [add,← ha (pres m ar)]

private theorem shrink [T2Space A] {G : Type} [Finite G] (D : G → C(A,A))
    {R : Set A} (S : A → E)
    (stab : ∀ i, D i t = t → ∀ᶠ a in 𝓝 t, a ∈ R → S a = S (D i a)) :
    ∃ V : Set A, IsOpen V ∧ t ∈ V ∧ ∀ i a, a ∈ V → D i a ∈ V → a ∈ R → S a = S (D i a) := by
  have two : ∀ᶠ z in 𝓝 (t,t), ∀ i, D i z.1 = z.2 → z.1 ∈ R → S z.1 = S z.2 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases h : D i t = t
    · filter_upwards [(continuous_fst.tendsto (t,t)).eventually (stab i h)] with z hz he hr
      exact (hz hr).trans (congrArg S he)
    · filter_upwards [(isClosed_eq ((D i).continuous.comp continuous_fst) continuous_snd).isOpen_compl.mem_nhds h]
        with z hz he
      exact (hz he).elim
  rw [nhds_prod_eq] at two
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp two
  obtain ⟨B,hB,oB,tB⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  exact ⟨B,oB,tB,fun i a ha hb ↦ sub (show (a,D i a) ∈ U ×ˢ V from ⟨(hB ha).1,(hB hb).2⟩) i rfl⟩
end Germs

variable {X A I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}
    {r : A ⟶ X} [Smooth (r ≫ π)] [IsQuasiProjective (r ≫ π)]
    {w : pullback i r ⟶ Sp ℂ} {Z : Resolution.Model w} {g : Z.Y ⟶ A} {e : Z.Y ⟶ P.Y}

/-- Uniform equality for every pair over the same good point. There is no
monodromy hypothesis and the auxiliary cover need not have finite fibres. -/
theorem orbit_invariance (hp : P.Resolves i π p) (hd : DenseRange i)
    (hg : Z.Resolves (pullback.snd i r) (r ≫ π) g) (dg : DenseRange (pullback.snd i r))
    (sq : e ≫ p = g ≫ r) (we : e ≫ P.π = Z.π)
    (t : (r ≫ π).An s₀) (meets : ∃ y : A, y ⤳ t.val.support ∧ r y ∈ range i)
    {G : Type} [Finite G] (D : G → End A) (base : ∀ j, D j ≫ r = r)
    (per : ∀ j, ∃ N : ℕ, 0 < N ∧ D j ^ N = 1)
    (orb : ∀ a b : (r ≫ π).An s₀, r.pt a.val = r.pt b.val → ∃ j, (D j).pt a.val = b.val)
    {E : Type} [TopologicalSpace E] {q : E → P.π.An s₀} (hq : IsCoveringMap q)
    (s : Z.π.An s₀ → E) {W : Set ((r ≫ π).An s₀)} (oW : IsOpen W) (ht : t ∈ W)
    (cs : ContinuousOn s (g.an hg.over ⁻¹' W)) (es : ∀ z, g.an hg.over z ∈ W → q (s z) = e.an we z)
    (u : (r ≫ π).An s₀ → Z.π.An s₀) (gu : ∀ a, g.an hg.over (u a) = a) :
    ∃ V : Set ((r ≫ π).An s₀), IsOpen V ∧ t ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V,
      r.an (π' := π) rfl a ∈ locus i π s₀ → r.pt a.val = r.pt b.val → s (u a) = s (u b) := by
  have := IsQuasiProjective.isSeparated (r ≫ π)
  have bp (j) (n : ℕ) : (D j ^ n : End A) ≫ r = r := by
    induction n with
    | zero => rw [pow_zero]; exact Category.id_comp _
    | succ n ih => rw [pow_succ,End.mul_def,Category.assoc,ih,base]
  have wd (j) (n : ℕ) : (D j ^ n : End A) ≫ r ≫ π = r ≫ π := by rw [← Category.assoc,bp]
  let F (j) (n : ℕ) : C((r ≫ π).An s₀,(r ≫ π).An s₀) :=
    ⟨(D j ^ n).an (wd j n),(D j ^ n).continuous_an (wd j n)⟩
  let R := r.an (π' := π) rfl ⁻¹' locus i π s₀
  have stab (j) (hj : F j 1 t = t) : ∀ᶠ a in 𝓝 t, a ∈ R → s (u a) = s (u (F j 1 a)) := by
    obtain ⟨N,pos,hN⟩ := per j
    have add (n m : ℕ) (a) : F j (n+m) a = F j n (F j m a) := by
      apply Subtype.ext
      change (D j ^ (n+m)).pt a.val = (D j ^ n).pt ((D j ^ m).pt a.val)
      rw [pow_add,End.mul_def,Scheme.pt.pt_comp]
    have fix (n : ℕ) : F j n t = t := by
      induction n with
      | zero => apply Subtype.ext; change (D j ^ 0).pt t.val = t.val; rw [pow_zero]; exact Scheme.pt.ext (Category.comp_id _)
      | succ n ih => rw [add,hj,ih]
    refine stable t (F j) fix add (s ∘ u) (R := R) ?_ pos ?_ ?_
    · intro n a ha
      have eq : r.an (π' := π) rfl (F j n a) = r.an (π' := π) rfl a := by
        apply Subtype.ext
        change r.pt ((D j ^ n).pt a.val) = r.pt a.val
        rw [← Scheme.pt.pt_comp,bp]
      exact (show r.an (π' := π) rfl (F j n a) ∈ locus i π s₀ from eq.symm ▸ ha)
    · intro a
      apply Subtype.ext
      change (D j ^ N).pt a.val = a.val
      rw [hN]; exact Scheme.pt.ext (Category.comp_id _)
    · intro l hl k m eq
      have period : (D j ^ m) ^ (l ^ k) = 1 := by rw [← pow_mul,mul_comm,← eq,hN]
      exact primary_invariance hp hd hg dg sq we t meets (D j ^ m) (bp j m)
        (congrArg Subtype.val (fix m)) hl period hq s oW ht cs es u gu
  obtain ⟨V,oV,tV,same⟩ := shrink t (fun j ↦ F j 1) (R := R) (s ∘ u) stab
  refine ⟨V,oV,tV,?_⟩
  intro a ha b hb good eq
  obtain ⟨j,hj⟩ := orb a b eq
  have h : F j 1 a = b := Subtype.ext (by change (D j ^ 1).pt a.val = b.val; rwa [pow_one])
  exact (same j a ha (h.symm ▸ hb) good).trans (congrArg (s ∘ u) h)

#print axioms orbit_invariance
end Positive.TheoremSix.Etale53

import Q474.Arithmetic.CodedContent
import Q474.Counter.NumberFieldTorsion

/-! Compute the exact number of roots of unity from a field presentation.
The larger factorial step is only used as a test exponent in a finite box. -/
namespace Q474.Decision.FieldCode
open Q474.Arithmetic Q474.Arithmetic.StackField
open OAI.NumberTheory.Transcendence.Effective
open scoped NumberField Classical
noncomputable section
universe u

def listCard {α : Type*} (l : List α) : ℕ := l.toFinset.card

theorem effective_listCard :
    Can (ALL (K : Type*) [ERep K], decEqE K ⟶ₑ INPUT l : List K, getE (listCard l)) := by
  eff_intro' K
  eff_list_induction x l ih
  · rw [show listCard ([] : List K) = 0 by simp [listCard]]
    eff
  eff_cases h : x ∈ l
  · eff
  · rw [show listCard (x :: l) = listCard l by
      simp only [listCard,List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)]]
    eff
  · rw [show listCard (x :: l) = listCard l + 1 by
      simp only [listCard,List.toFinset_cons,Finset.card_insert_of_notMem
        (List.mem_toFinset.not.mpr h)]]
    eff

variable {K : Type*} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}

theorem unity_box (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) {x : K}
    (hx : x ^ autoStep rel 1 = 1) : x ∈ candidateBox a rel [] := by
  obtain ⟨t,ht,ht'⟩ := trace_root_box a hgen (Rational.rootBound rel) (familyBound rel [])
    (Rational.bundleDen []) (Nat.succ_pos _) (familyBound_pos _ _) (Rational.bundleDen_pos _)
    ha 1 (by rw [mul_one]; exact isIntegral_natCast _) (Rational.root_norm hr)
    (fun σ => by rw [map_one,norm_one]; exact_mod_cast familyBound_pos rel [])
    (autoStep_spec hgen hr Nat.zero_lt_one).1 hx
  obtain ⟨js,hjs,heq⟩ := trace_digits (traceDualPower a hgen) t ht
  rw [candidateBox, dualValues_eq hgen hr, hr.1,trialBox,List.length_ofFn]
  exact List.mem_map.mpr ⟨js,hjs,(congrArg (fun b : K => b / (Rational.bundleDen [] : K))
    heq).trans ht'.symm⟩

def unityCount (a : K) (rel : List Rational.Code) :=
  listCard ((candidateBox a rel []).filter fun x => decide (x ^ autoStep rel 1 = 1))

theorem unityCount_eq (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) :
    unityCount a rel = NumberField.Units.torsionOrder K := by
  let T := NumberField.Units.torsion K
  let : Fintype T := Fintype.ofFinite T
  let f : T → K := fun x => algebraMap (𝓞 K) K ((x.val : (𝓞 K)ˣ) : 𝓞 K)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Units.ext (NumberField.RingOfIntegers.ext h))
  have he : ((candidateBox a rel []).filter fun x => decide (x ^ autoStep rel 1 = 1)).toFinset =
      Finset.univ.image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter,decide_eq_true_eq,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,hx⟩
      have hn := (autoStep_spec hgen hr Nat.zero_lt_one).1
      let z : 𝓞 K := ⟨x, IsIntegral.of_pow hn (by rw [hx]; exact isIntegral_one)⟩
      have hz : z ^ autoStep rel 1 = 1 := by
        apply NumberField.RingOfIntegers.ext
        change algebraMap (𝓞 K) K (z ^ autoStep rel 1) = algebraMap (𝓞 K) K 1
        rw [map_pow, map_one]
        exact hx
      let u := Units.ofPowEqOne z _ hz hn.ne'
      have hu : u ∈ T := isOfFinOrder_iff_pow_eq_one.mpr
        ⟨_,hn,Units.pow_ofPowEqOne hz hn.ne'⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      have hx : f u ^ autoStep rel 1 = 1 := by
        let v : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u.val
        have hv : IsOfFinOrder v := isOfFinOrder_iff_pow_eq_one.mpr
          ⟨_,NumberField.Units.torsionOrder_pos K,by
            unfold v
            rw [← map_pow,NumberField.Units.pow_torsionOrder_eq_one K u.property,map_one]⟩
        exact congrArg Units.val ((autoStep_spec hgen hr Nat.zero_lt_one).2.2.1 v hv)
      exact ⟨unity_box hgen ha hr hx,hx⟩
  rw [unityCount, listCard, he, Finset.card_image_of_injective _ hf,Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rfl

end
end Q474.Decision.FieldCode

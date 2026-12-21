import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare

/-!
# epmms_failure_iff_double_split

Topic: fair_division   Node: 4afe0c525575

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

For disjoint bundles, pairwise satisfaction of the first toward the second fails exactly when the bundles can each be split into two parts with both parts of the second strictly more valuable than the corresponding parts of the first.
-/

open E3130 Finset

theorem epmms_failure_iff_double_split {m : ℕ} (v : Fin m → ℝ) (A B : Goods m)
    (hd : Disjoint A B) :
    (¬ ok v A B) ↔ ∃ V ⊆ A, ∃ W ⊆ B, worth v V < worth v W ∧
      worth v (A \ V) < worth v (B \ W) := by
  classical
  have add {S T : Goods m} (d : Disjoint S T) :
      worth v (S ∪ T) = worth v S + worth v T := sum_union d
  have calc_split {V W : Goods m} (ha : V ⊆ A) (hb : W ⊆ B) :
      (worth v A < worth v ((A \ V) ∪ W) ∧ worth v A < worth v ((A ∪ B) \ ((A \ V) ∪ W))) ↔
      (worth v V < worth v W ∧ worth v (A \ V) < worth v (B \ W)) := by
    have e : (A ∪ B) \ ((A \ V) ∪ W) = V ∪ (B \ W) := by
      ext g
      have h : g ∈ V → g ∈ A := fun b => ha b
      have k : g ∈ W → g ∈ B := fun b => hb b
      have z : g ∈ A → g ∉ B := fun b => disjoint_left.mp hd b
      simp only [mem_union,mem_sdiff]
      tauto
    have d1 : Disjoint (A \ V) W := hd.mono sdiff_subset hb
    have d2 : Disjoint V (B \ W) := hd.mono ha sdiff_subset
    rw [e,add d1,add d2]
    have eq : worth v (A \ V) + worth v V = worth v A := sum_sdiff ha
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  haveI : Nonempty {T : Goods m // T ⊆ A ∪ B} := ⟨⟨∅,empty_subset _⟩⟩
  constructor
  · intro h
    by_contra bad
    apply h
    unfold ok pairwise_maximin_share
    apply ciSup_le
    intro T
    by_contra! hi
    have ha : A \ T.val ⊆ A := sdiff_subset
    have hb : B ∩ T.val ⊆ B := inter_subset_left
    have e : (A \ (A \ T.val)) ∪ (B ∩ T.val) = T.val := by
      ext g
      have ht : g ∈ T.val → g ∈ A ∪ B := fun b => T.property b
      simp only [mem_union,mem_sdiff,mem_inter] at ht ⊢
      tauto
    refine bad ⟨_,ha,_,hb,(calc_split ha hb).mp ?_⟩
    rw [e]
    exact lt_min_iff.mp hi
  · rintro ⟨V,ha,W,hb,h⟩ sat
    let T : {T : Goods m // T ⊆ A ∪ B} :=
      ⟨(A \ V) ∪ W,union_subset_union sdiff_subset hb⟩
    let f := fun T : {T : Goods m // T ⊆ A ∪ B} =>
      min (worth v T.val) (worth v ((A ∪ B) \ T.val))
    have w : f T ≤ worth v A := (le_ciSup (Set.finite_range f).bddAbove T).trans sat
    exact (show worth v A < f T from lt_min_iff.mpr ((calc_split ha hb).mpr h)).not_ge w

import AFTD.Prelude

/-!
# uniform_capacity_fractional_marginal_realization

Topic: online_algorithms   Node: 3744379a1a94

Provenance: helper lemma. OP-3532, randomized rounding of the prior-blind selector.

Any vector of probabilities supported in an active set and of total mass at most the integer capacity is the marginal vector of a probability law on active subsets of size at most that capacity.
-/

open Finset
set_option maxHeartbeats 2200000

theorem uniform_capacity_fractional_marginal_realization {n k : ℕ} (R : Finset (Fin n))
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hs : ∑ i, z i ≤ k)
    (hr : ∀ i, i ∉ R → z i = 0) :
    ∃ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      (∀ S, ¬(S ⊆ R ∧ S.card ≤ k) → p S = 0) ∧
      ∀ i, (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), p S) = z i := by
  classical
  let frac (y : Fin n → ℝ) := univ.filter (fun i => 0 < y i ∧ y i < 1)
  suffices aux : ∀ d : ℕ, ∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc 0 1) → (∑ i, y i) ≤ k →
      (∀ i, i ∉ R → y i = 0) → (frac y).card ≤ d →
      ∃ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
        (∀ S, ¬(S ⊆ R ∧ S.card ≤ k) → p S = 0) ∧
        ∀ i, (∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), p S) = y i from
    aux _ z hz hs hr le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro y h bounds supp hd
    let A := univ.filter (fun i => y i = 1)
    let B := univ.filter (fun i => 0 < y i)
    have AB : A ⊆ B := by
      intro i hi
      simp [A] at hi
      simp [B,hi]
    have BR : B ⊆ R := by
      intro i hi
      exact by_contra fun e => by simpa [B,supp i e] using hi
    have count : (A.card:ℝ) ≤ ∑ i, y i := by
      calc
        _ = ∑ _i ∈ A, (1:ℝ) := by simp
        _ = ∑ i ∈ A, y i := sum_congr rfl fun i hi => (mem_filter.mp hi).2.symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (h i).1
    have small : A.card ≤ k := by exact_mod_cast count.trans bounds
    by_cases hf : (frac y).Nonempty
    · obtain ⟨T,at',tb,size⟩ := exists_subsuperset_card_eq AB
        (le_min small (card_le_card AB)) (min_le_right k B.card)
      have ok : T ⊆ R ∧ T.card ≤ k := ⟨tb.trans BR,size.le.trans (min_le_left _ _)⟩
      let v (i) := if i ∈ T then y i else 1-y i
      obtain ⟨j,hj,hmin⟩ := exists_min_image (frac y) v hf
      let a := v j
      have fr (i) : i ∈ frac y ↔ 0 < y i ∧ y i < 1 := by simp [frac]
      have qj := (fr j).mp hj
      have ha : 0 < a ∧ a < 1 := by dsimp [a,v]; split <;> constructor <;> linarith [qj.1,qj.2]
      have low (i) : a ≤ v i := by
        by_cases ii : i ∈ frac y
        · exact hmin _ ii
        rw [fr] at ii
        have hy := h i
        by_cases it : i ∈ T
        · have pos := (mem_filter.mp (tb it)).2
          simp only [v,if_pos it]
          exact ha.2.le.trans (le_of_not_gt fun lt => ii ⟨pos,lt⟩)
        · have ne : y i ≠ 1 := fun e => it (at' (mem_filter.mpr ⟨mem_univ i,e⟩))
          have neg : ¬ 0 < y i := fun e => ii ⟨e,lt_of_le_of_ne hy.2 ne⟩
          simp only [v,if_neg it]
          linarith [ha.2]
      let y' (i) := (y i - if i ∈ T then a else 0)/(1-a)
      have ap : 0 < 1-a := by linarith [ha.2]
      have good (i) : y' i ∈ Set.Icc 0 1 := by
        have l := low i
        have hy := h i
        dsimp only [y']
        constructor
        · apply div_nonneg _ ap.le
          by_cases hit : i ∈ T
          · simp [v,hit] at l ⊢; exact l
          · simp [hit,hy.1]
        · rw [div_le_iff₀ ap,one_mul]
          by_cases hit : i ∈ T <;> simp [v,hit] at l ⊢ <;> linarith [hy.2]
      have sup' (i) (ni : i ∉ R) : y' i = 0 := by
        have hit : i ∉ T := fun e => ni (ok.1 e)
        simp [y',hit,supp i ni]
      have subset : frac y' ⊆ frac y := by
        intro i hi
        have q : 0 < y' i ∧ y' i < 1 := by simpa [frac] using hi
        rw [fr]
        have p : 0 < y i - (if i ∈ T then a else 0) := by
          simpa only [zero_mul] using (lt_div_iff₀ ap).mp q.1
        have m : y i - (if i ∈ T then a else 0) < 1-a := by
          simpa only [one_mul] using (div_lt_iff₀ ap).mp q.2
        by_cases it : i ∈ T <;> simp only [it, if_false, if_true] at p m <;> constructor <;> linarith [ha.1]
      have jn : j ∉ frac y' := by
        intro hj'
        have q : 0 < y' j ∧ y' j < 1 := by simpa [frac] using hj'
        by_cases hT : j ∈ T
        · simpa [y',hT,a,v] using q.1
        · have eq : a = 1-y j := by simp [a,v,hT]
          have yj : 1-a = y j := by linarith
          simpa [y',hT,yj, qj.1.ne'] using q.2
      have shrink := card_lt_card (show frac y' ⊂ frac y from ⟨subset,fun h => jn (h hj)⟩)
      have cap : ∑ i, y' i ≤ k := by
        have upper : ∑ i, y i ≤ (min k B.card:ℕ) := by
          rw [Nat.cast_min]
          apply le_min bounds
          have r : ∑ i ∈ B, y i = ∑ i, y i := by
            apply sum_subset (subset_univ _)
            intro i _ hi
            simp [B] at hi
            exact le_antisymm hi (h i).1
          rw [← r]
          exact (sum_le_sum (s:=B) (fun i _ => (h i).2)).trans (by simp)
        have he : ∑ i, (if i ∈ T then a else (0:ℝ)) = T.card * a := by
          rw [←sum_filter,show univ.filter (fun i => i ∈ T) = T by ext; simp]
          simp
        dsimp only [y']
        rw [←sum_div,sum_sub_distrib,he,div_le_iff₀ ap]
        have hT : (T.card:ℝ) ≤ k := by exact_mod_cast ok.2
        rw [←size] at upper
        nlinarith [mul_le_mul_of_nonneg_right hT ap.le]
      obtain ⟨p,pn,ps,pv,pm⟩ := ih _ (lt_of_lt_of_le shrink hd) y' good cap sup' le_rfl
      refine ⟨fun S => (if S=T then a else 0) + (1-a)*p S, ?_, ?_, ?_, ?_⟩
      · intro S
        exact add_nonneg (by split; exact ha.1.le; exact le_rfl) (mul_nonneg ap.le (pn S))
      · simp [sum_add_distrib,← mul_sum,ps]
      · intro S bad
        have ne : S ≠ T := fun e => bad (e.symm ▸ ok)
        simp [ne,pv _ bad]
      · intro i
        rw [sum_add_distrib,←mul_sum,pm]
        simp only [sum_ite_eq',mem_filter,mem_univ,true_and,y',mul_div_cancel₀ _ ap.ne']
        ring
    · refine ⟨fun S => if S=A then 1 else 0, ?_, by simp, ?_, ?_⟩
      · intro S; dsimp; split <;> norm_num
      · intro S bad
        have ne : S ≠ A := fun e => bad (e.symm ▸ (show A ⊆ R ∧ A.card ≤ k from ⟨AB.trans BR,small⟩))
        simp [ne]
      · intro i
        by_cases h1 : y i = 1
        · simp [A,h1]
        · have h0 : y i = 0 := (h i).1.eq_or_lt.elim Eq.symm (fun e => False.elim
            (hf ⟨i,mem_filter.mpr ⟨mem_univ i,e,lt_of_le_of_ne (h i).2 h1⟩⟩))
          simp [A,h0]

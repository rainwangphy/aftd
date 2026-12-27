import AFTD.Prelude

/-!
# ejr_discounted_completion

Topic: social_choice   Node: 9777b9f44918

Provenance: helper lemma. OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Propositions 7 and 8 for single-size charging and the adjacent-size guarantee, and arXiv:2612.35194 pp. 2–3 for the open ranking question. The contribution here is a single fixed payment across many deadlines after crediting promised approvals.

Consider demands indexed by a time k, a level r and a nonempty voter set F with at least r common approvals. Each voter has a nonnegative rational budget and an integer bonus for each k and r. Suppose each member of each demanding F has bonus plus budget times the size of F at least r. One fixed set of candidates, of size at most the sum of the budgets, gives every demand some member with at least r approvals including their bonus.
-/

open Finset
set_option maxHeartbeats 1800000 in

theorem ejr_discounted_completion {n m : ℕ} (A : Fin n → Finset (Fin m))
    (needs : ℕ → ℕ → Finset (Fin n) → Prop)
    (bonus : ℕ → ℕ → Fin n → ℕ) (p : Fin n → ℚ)
    (nonneg : ∀ i, 0 ≤ p i)
    (valid : ∀ k r F, needs k r F → F.Nonempty ∧
      r ≤ (Finset.univ.filter fun c => ∀ i ∈ F, c ∈ A i).card)
    (price : ∀ k r F, needs k r F → ∀ i ∈ F,
      (r : ℚ) ≤ (bonus k r i : ℚ) + p i * F.card) :
    ∃ W : Finset (Fin m), (W.card : ℚ) ≤ ∑ i, p i ∧
      ∀ k r F, needs k r F → ∃ i ∈ F, r ≤ (A i ∩ W).card + bonus k r i := by
  classical
  let active (W : Finset (Fin m)) (k r : ℕ) (F : Finset (Fin n)) :=
    needs k r F ∧ ∀ i ∈ F, (A i ∩ W).card + bonus k r i < r
  have fill (b : ℕ) (W : Finset (Fin m)) (q : Fin n → ℚ)
      (space : m ≤ W.card + b) (pos : ∀ i, 0 ≤ q i)
      (fund : ∀ k r F, active W k r F → ∀ i ∈ F,
        (r : ℚ) ≤ ((A i ∩ W).card : ℚ) + bonus k r i + q i * F.card) :
      ∃ V : Finset (Fin m), (V.card : ℚ) ≤ W.card + ∑ i, q i ∧
        ∀ k r F, needs k r F → ∃ i ∈ F, r ≤ (A i ∩ V).card + bonus k r i := by
    induction b using Nat.strong_induction_on generalizing W q with
    | h b ih =>
      let T := univ.filter fun F => ∃ k r, active W k r F
      by_cases ne : T.Nonempty
      case neg =>
        refine ⟨W,le_add_of_nonneg_right (sum_nonneg fun i _ => pos i),?_⟩
        intro k r F nf
        by_contra! all
        exact ne ⟨F,mem_filter.mpr ⟨mem_univ _,k,r,nf,all⟩⟩
      obtain ⟨G,gT,best⟩ := T.exists_max_image Finset.card ne
      obtain ⟨k,r,ag⟩ := (mem_filter.mp gT).2
      obtain ⟨gne,common⟩ := valid k r G ag.1
      have gc : 0 < (G.card : ℚ) := by exact_mod_cast card_pos.mpr gne
      obtain ⟨c,out,approve⟩ : ∃ c ∉ W, ∀ i ∈ G, c ∈ A i := by
        by_contra! none
        obtain ⟨i,gi⟩ := gne
        have low := ag.2 i gi
        apply (show (A i ∩ W).card < r by omega).not_ge
        apply common.trans
        apply card_le_card
        intro c hc
        have ok := (mem_filter.mp hc).2
        refine mem_inter.mpr ⟨ok i gi,?_⟩
        by_contra miss
        obtain ⟨j,gj,notin⟩ := none c miss
        exact notin (ok j gj)
      let debit (i : Fin n) : ℚ := if i ∈ G then 1 / (G.card : ℚ) else 0
      let next := fun i => q i - debit i
      have paid : ∑ i, debit i = 1 := by
        unfold debit
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        field_simp
      have enough (i : Fin n) : 0 ≤ next i := by
        apply sub_nonneg.mpr
        unfold debit
        split
        · rename_i gi
          apply (div_le_iff₀ gc).mpr
          have old : ((A i ∩ W).card : ℚ) + bonus k r i + 1 ≤ r := by
            exact_mod_cast (show (A i ∩ W).card + bonus k r i + 1 ≤ r from ag.2 i gi)
          linarith only [old,fund k r G ag i gi]
        · exact pos i
      have funded (j l : ℕ) (F : Finset (Fin n)) (af : active (insert c W) j l F)
          (i : Fin n) (fi : i ∈ F) :
          (l : ℚ) ≤ ((A i ∩ insert c W).card : ℚ) + bonus j l i + next i * F.card := by
        have mono (v) : (A v ∩ W).card ≤ (A v ∩ insert c W).card :=
          card_le_card (inter_subset_inter_left (subset_insert c W))
        have old : active W j l F :=
          ⟨af.1,fun v fv => lt_of_le_of_lt (Nat.add_le_add_right (mono v) _) (af.2 v fv)⟩
        have bound := fund j l F old i fi
        unfold next debit
        by_cases gi : i ∈ G
        · rw [if_pos gi,inter_insert_of_mem (approve i gi),card_insert_of_notMem
            (fun h => out (mem_inter.mp h).2),Nat.cast_add,Nat.cast_one,sub_mul]
          have fg : (F.card : ℚ) ≤ G.card := by
            exact_mod_cast best F (mem_filter.mpr ⟨mem_univ _,j,l,old⟩)
          have fee : 1 / (G.card : ℚ) * F.card ≤ 1 := by
            rw [div_mul_eq_mul_div,one_mul]
            exact (div_le_iff₀ gc).mpr (by rw [one_mul]; exact fg)
          linarith only [fee,bound]
        rw [if_neg gi,sub_zero]
        have grow : ((A i ∩ W).card : ℚ) ≤ (A i ∩ insert c W).card := by exact_mod_cast mono i
        linarith only [grow,bound]
      have size : (insert c W).card ≤ m := by simpa using card_le_univ (insert c W)
      have plus := card_insert_of_notMem out
      obtain ⟨V,cost,ok⟩ := ih (b-1) (by omega) (insert c W) next (by omega) enough funded
      refine ⟨V,cost.trans ?_,ok⟩
      unfold next
      rw [sum_sub_distrib,paid,plus,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
  obtain ⟨V,cost,ok⟩ := fill m ∅ p (by simp) nonneg (by
    intro k r F h i fi
    simpa using price k r F h.1 i fi)
  exact ⟨V,by simpa using cost,ok⟩

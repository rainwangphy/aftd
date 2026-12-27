import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPooledReserve
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_completion_from_pooled_reserve

Topic: social_choice   Node: e11f2cffd0c0

Provenance: helper lemma. OP-22, arXiv:2007.01795 Q2. Proof of the fixed-target guarantee behind the alternative credit test obstructed by ejr_pooled_reserve_trap. Related largest-demand argument in arXiv:2302.01989, Proposition 7.

For a nonempty electorate and a target size t at most the number of candidates, suppose a partial committee W of size at most t has pooled reserves. Then there exists a size-t committee satisfying extended justified representation and containing W.
-/

open Finset
set_option maxHeartbeats 1500000 in
private theorem pooled_advance {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (hn : 0 < n) (hw : W.card < t) (ht : t ≤ m)
    (pay : ejr_pooled_reserve A W t) :
    ∃ c ∉ W, ejr_pooled_reserve A (insert c W) t := by
  classical
  let Active := fun (l : ℕ) (G : Finset (Fin n)) =>
    1 ≤ l ∧ is_ejr_cohesive_group A t l G ∧ ∀ i ∈ G, (A i ∩ W).card < l
  let levels := (range (m+1)).filter fun l => ∃ G, Active l G
  have inL (l) (G) (a : Active l G) : l ∈ levels := by
    have le := a.2.1.2.trans (card_le_univ _)
    rw [Fintype.card_fin] at le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),G,a⟩
  by_cases h : levels.Nonempty
  · let l := levels.max' h
    obtain ⟨G,one,co,low⟩ : ∃ G, Active l G := (mem_filter.mp (max'_mem levels h)).2
    have hg : G.Nonempty := card_pos.mp (by
      have := lt_of_lt_of_le (Nat.mul_pos one hn) co.1
      by_contra! bad
      simp [show G.card = 0 by omega] at this)
    have pick : ∃ c, c ∉ W ∧ ∀ i ∈ G, c ∈ A i := by
      by_contra! no
      obtain ⟨i,hi⟩ := hg
      apply (low i hi).not_ge
      refine co.2.trans (card_le_card ?_)
      intro c hc
      have a := (mem_filter.mp hc).2
      refine mem_inter.mpr ⟨a i hi,?_⟩
      by_contra miss
      obtain ⟨j,hj,notin⟩ := no c miss
      exact notin (a j hj)
    obtain ⟨c,miss,all⟩ := pick
    obtain ⟨q,nonneg,budget,rate⟩ := pay
    let price (i : Fin n) := if i ∈ G then q i / ((l - (A i ∩ W).card : ℕ) : ℚ) else 0
    let next (i : Fin n) := q i - price i
    have cover (i : Fin n) : 0 ≤ next i := by
      unfold next price
      split
      · rename_i hi
        have a := low i hi
        apply sub_nonneg.mpr
        exact div_le_self (nonneg _) (by exact_mod_cast (show 1 ≤ l - (A i ∩ W).card by omega))
      · simpa using nonneg i
    refine ⟨c,miss,next,cover,?_,?_⟩
    · have payment : 1 ≤ ∑ i, price i := by
        unfold price
        rw [← sum_filter]
        simpa using rate l one G co low
      unfold next
      rw [sum_sub_distrib,card_insert_of_notMem miss,Nat.cast_add,Nat.cast_one]
      linarith only [payment,budget]
    · intro r hr H hco hlow
      have old (j) (hj : j ∈ H) : (A j ∩ W).card < r :=
        lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (hlow j hj)
      have rl : r ≤ l := le_max' levels r (inL r H ⟨hr,hco,old⟩)
      apply (rate r hr H hco old).trans
      apply sum_le_sum
      intro i hi
      let x := (A i ∩ W).card
      let y := (A i ∩ insert c W).card
      have xy : x ≤ y := card_le_card (inter_subset_inter_left (subset_insert c W))
      have yr : y < r := hlow i hi
      have h₁ : (0 : ℚ) < ((r-x : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-x by omega)
      have h₂ : (0 : ℚ) < ((r-y : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-y by omega)
      change q i / ((r-x : ℕ) : ℚ) ≤ next i / ((r-y : ℕ) : ℚ)
      by_cases g : i ∈ G
      · have step : y = x+1 := by
          unfold y x
          rw [inter_insert_of_mem (all i g),card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
        have eq : ((r-x : ℕ) : ℚ) = ((r-y : ℕ) : ℚ)+1 :=
          by exact_mod_cast (show r-x = r-y+1 by omega)
        have d : ((r-x : ℕ) : ℚ) ≤ ((l-x : ℕ) : ℚ) := by
          exact_mod_cast (show r-x ≤ l-x by omega)
        have v : (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ) ≤ q i := by
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ (h₁.trans_le d)).mpr (mul_le_mul_of_nonneg_left d (nonneg _))
        rw [div_le_div_iff₀ h₁ h₂]
        unfold next price
        rw [if_pos g,sub_mul]
        change q i * ((r-y : ℕ) : ℚ) ≤ q i * ((r-x : ℕ) : ℚ) -
          (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ)
        rw [eq] at v ⊢
        linarith only [v]
      · unfold next price
        rw [if_neg g,sub_zero]
        exact div_le_div_of_nonneg_left (nonneg i) h₂
          (by exact_mod_cast (show r-y ≤ r-x by omega))
  · obtain ⟨c,_,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show W.card < (univ : Finset (Fin m)).card by simp; omega)
    refine ⟨c,miss,fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · rw [sum_const_zero,zero_add,card_insert_of_notMem miss]
      exact_mod_cast (show W.card + 1 ≤ t from hw)
    · intro l hl G co low
      have old (j) (hj : j ∈ G) : (A j ∩ W).card < l :=
        lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (low j hj)
      exact (h ⟨l,inL l G ⟨hl,co,old⟩⟩).elim

theorem ejr_completion_from_pooled_reserve {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (hn : 0 < n) (hw : W.card ≤ t) (ht : t ≤ m)
    (pay : ejr_pooled_reserve A W t) :
    ∃ V : Finset (Fin m), W ⊆ V ∧ is_ejr_committee A t V := by
  have grow (k : ℕ) (lo : W.card ≤ k) (hi : k ≤ t) :
      ∃ V : Finset (Fin m), W ⊆ V ∧ V.card = k ∧ ejr_pooled_reserve A V t := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨W,Subset.rfl,rfl,pay⟩
    | succ k hk ih =>
      obtain ⟨V,sub,size,b⟩ := ih (by omega)
      obtain ⟨c,hc,ok⟩ := pooled_advance A V hn (by omega) ht b
      exact ⟨insert c V,sub.trans (subset_insert _ _),by rw [card_insert_of_notMem hc,size],ok⟩
  obtain ⟨V,sub,hv,b⟩ := grow t hw le_rfl
  refine ⟨V,sub,hv,?_⟩
  intro l hl G co
  by_contra! low
  obtain ⟨q,nonneg,budget,rate⟩ := b
  rw [hv] at budget
  have pos := rate l hl G co low
  have zero (i) : q i = 0 := by
    have le : q i ≤ ∑ j, q j := single_le_sum (f := q) (fun j _ => nonneg j) (mem_univ i)
    linarith only [nonneg i, budget, le]
  norm_num [zero] at pos

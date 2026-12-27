import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_future_reserve_step

Topic: social_choice   Node: ed74ed68c93a

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

Suppose the electorate is nonempty, |W| is strictly below t and t is at most the number of candidates. If W has a reserve for t, at least one candidate outside W can be added while preserving a reserve at the same target.
-/

open Finset
set_option maxHeartbeats 1500000 in

theorem ejr_future_reserve_step {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (hn : 0 < n) (hw : W.card < t) (ht : t ≤ m)
    (pay : ejr_future_reserve A W t) :
    ∃ c ∉ W, ejr_future_reserve A (insert c W) t := by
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
    obtain ⟨D,d,q,budget,rate⟩ := pay
    let cost := fun i => if i ∈ G then D else 0
    let q' := fun i => l*q i - cost i
    have eq (i : Fin n) : q' i + cost i = l*q i := by
      unfold q'
      apply Nat.sub_add_cancel
      by_cases inG : i ∈ G
      · have lower := rate l one G co low i inG
        have := Nat.mul_le_mul_right D (show (A i ∩ W).card + 1 ≤ l from low i inG)
        rw [Nat.add_mul,one_mul] at this
        unfold cost
        rw [if_pos inG]
        omega
      · simp [cost,inG]
    refine ⟨c,miss,l*D,Nat.mul_pos one d,q',?_,?_⟩
    · have sumCost : ∑ i, cost i = G.card * D := by simp [cost]
      have paid := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
      rw [sum_add_distrib,sumCost,← mul_sum] at paid
      rw [card_insert_of_notMem miss]
      nlinarith only [Nat.mul_le_mul_left l budget, Nat.mul_le_mul_right D co.1,
        congrArg (fun x : ℕ => x*t) paid]
    · intro r hr H hco hlow i hi
      have old (j) (hj : j ∈ H) : (A j ∩ W).card < r :=
        lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (hlow j hj)
      have rl : r ≤ l := le_max' levels r (inL r H ⟨hr,hco,old⟩)
      have bound := Nat.mul_le_mul_left l (rate r hr H hco old i hi)
      have qi := eq i
      by_cases g : i ∈ G
      · have e : A i ∩ insert c W = insert c (A i ∩ W) := by
          ext x
          by_cases e : x = c
          · subst x; simp [all i g]
          · simp [e]
        rw [e,card_insert_of_notMem (fun h => miss (mem_inter.mp h).2)]
        simp only [cost,if_pos g] at qi
        nlinarith only [bound, Nat.mul_le_mul_right D rl, congrArg (fun x : ℕ => r*x) qi]
      · simp only [cost,if_neg g,add_zero] at qi
        have inc : (A i ∩ W).card ≤ (A i ∩ insert c W).card :=
          card_le_card (inter_subset_inter_left (subset_insert c W))
        rw [qi]
        nlinarith only [bound,Nat.mul_le_mul_right (l*D) inc]
  · obtain ⟨c,_,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show W.card < (univ : Finset (Fin m)).card by simp; omega)
    refine ⟨c,miss,1,by decide,fun _ => 0,?_,?_⟩
    · simpa [card_insert_of_notMem miss] using Nat.mul_le_mul_right n hw
    · intro l hl G co low i hi
      have old (j) (hj : j ∈ G) : (A j ∩ W).card < l :=
        lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (low j hj)
      exact (h ⟨l,inL l G ⟨hl,co,old⟩⟩).elim

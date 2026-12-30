import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingTwoRates
import AFTD.Kb.GameTheoryEconomics.EjrReservedGroupRate
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_of_high_blocks

Topic: social_choice   Node: 98656f5491f7

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

Let q be positive and take disjoint blocks each of at least q voters. Every cohesive claim strictly above the individual rate must either meet a block cohesive at that same level and size, or have at least q members and level times n at most kq. Under these conditions there is one ranking satisfying EJR at every size.
-/

open Finset

theorem ejr_ranking_of_high_blocks {n m q : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (hq : 0 < q) (R : Finset (Finset (Fin n)))
    (sizes : ∀ B ∈ R, q ≤ B.card)
    (dis : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C)
    (cover : ∀ k, k ≤ m → ∀ l, k/n < l → ∀ G : Finset (Fin n), is_ejr_cohesive_group A k l G →
      (q ≤ G.card ∧ l*n ≤ k*q) ∨
        ∃ B ∈ R, ¬Disjoint G B ∧ is_ejr_cohesive_group A k l B) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  let C := fun B : Finset (Fin n) => univ.filter fun c => ∀ i ∈ B, c ∈ A i
  let X := fun k : ℕ => fun B : Finset (Fin n) =>
    ((C B).toList.take (k*B.card/n)).toFinset
  let V := fun k => R.biUnion (X k)
  let d := fun i => (R.filter fun B => i ∈ B).sup fun B => (C B).card
  have count (k B) : (X k B).card = min (k*B.card/n) (C B).card := by
    have nd := (List.take_sublist (k*B.card/n) (C B).toList).nodup (C B).nodup_toList
    unfold X
    rw [List.toFinset_card_of_nodup nd,List.length_take,length_toList]
  have inc k B (b : B ∈ R) i (u : i ∈ B) :
      min (k*B.card/n) (C B).card ≤ (A i ∩ V k).card := by
    rw [← count]
    apply card_le_card
    intro c hc
    have mem : c ∈ C B := mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
    exact mem_inter.mpr ⟨(mem_filter.mp mem).2 i u,mem_biUnion.mpr ⟨B,b,hc⟩⟩
  have atB B (b : B ∈ R) i (u : i ∈ B) : d i = (C B).card := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := fun B => (C B).card)
      (mem_filter.mpr ⟨b,u⟩))
    intro D hD
    obtain ⟨e,v⟩ := mem_filter.mp hD
    have eq : B = D := by
      by_contra f
      exact disjoint_left.mp (dis B b D e f) u v
    rw [eq]
  refine ejr_ranking_two_rates A hn hq V d ?_ ?_ ?_ ?_
  · intro j k jk c h
    obtain ⟨B,b,cb⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨B,b,List.mem_toFinset.mpr ?_⟩
    have t : j*B.card/n ≤ k*B.card/n := Nat.div_le_div_right (Nat.mul_le_mul_right B.card jk)
    apply List.mem_of_mem_take (i := j*B.card/n)
    rw [List.take_take,min_eq_left t]
    exact List.mem_toFinset.mp cb
  · intro k _ i
    by_cases yes : ∃ B ∈ R, i ∈ B
    · obtain ⟨B,b,u⟩ := yes
      rw [atB B b i u,min_comm]
      exact le_trans (min_le_min (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ (sizes B b))) le_rfl) (inc k B b i u)
    · have h : d i ≤ 0 := by
        exact Finset.sup_le fun B hB => (yes ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2⟩).elim
      exact (min_le_left _ _).trans (h.trans (Nat.zero_le _))
  · intro k _
    let pay := fun i => k*q - n*(k*q/n-d i)
    have per (i) : pay i + n*(k*q/n-d i) = k*q := by
      refine Nat.sub_add_cancel ?_
      exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    have payB B (b : B ∈ R) : n*q*(X k B).card ≤ ∑ i ∈ B, pay i := by
      have e : (∑ i ∈ B, pay i) + B.card*(n*(k*q/n-(C B).card)) = B.card*(k*q) := by
        rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
        calc
          _ = ∑ _i ∈ B, k*q := sum_congr rfl fun i u => by
            rw [← atB B b i u]
            exact per i
          _ = _ := by rw [sum_const,smul_eq_mul]
      rw [count]
      exact Nat.le_of_add_le_add_right (le_trans
        (ejr_reserved_group_rate (k:=k) (d:=(C B).card) hn (sizes B b)) e.ge)
    have paid : n*q*(V k).card ≤ ∑ i, pay i := calc
      _ ≤ n*q*∑ B ∈ R, (X k B).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ B ∈ R, n*q*(X k B).card := mul_sum _ _ _
      _ ≤ ∑ B ∈ R, ∑ i ∈ B, pay i := sum_le_sum payB
      _ = ∑ i ∈ R.biUnion id, pay i := by
        rw [sum_biUnion (show Set.PairwiseDisjoint (↑R : Set (Finset (Fin n))) id from
          fun B b D e ne => dis B b D e ne)]
        rfl
      _ ≤ ∑ i, pay i := sum_le_sum_of_subset (subset_univ _)
    have total : (∑ i, pay i) + n * ∑ i, (k*q/n-d i) = n*(k*q) := by
      rw [mul_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin n, k*q := sum_congr rfl fun i _ => per i
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [mul_add,← mul_assoc,mul_comm n (V k).card,mul_assoc,
      mul_comm (V k).card (n*q)]
    omega
  · intro k km l hl G h
    rcases cover k km l hl G h with ⟨u,v⟩ | ⟨B,b,hit,co⟩
    · exact Or.inr ⟨u,(Nat.le_div_iff_mul_le hn).mpr v⟩
    obtain ⟨i,gi,bi⟩ := not_disjoint_iff.mp hit
    exact Or.inl ⟨i,gi,le_trans (le_min
      ((Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm k]; exact co.1)) co.2) (inc k B b i bi)⟩

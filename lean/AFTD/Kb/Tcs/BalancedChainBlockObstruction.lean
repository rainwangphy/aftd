import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainIntervalLowerBound
import AFTD.Kb.Tcs.BalancedChainProjectRanks
import AFTD.Kb.Tcs.BalancedChainBlockError

/-!
# balanced_chain_block_obstruction

Topic: combinatorics   Node: 602b754bc71c

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Suppose U is partitioned into a residual set R and 2d disjoint blocks of size t>0, each with a designated representative. A half-set Z of R has discrepancy at most t on every member of F restricted to R. For each member of F, the representative indices it contains form at most m intervals and, apart from at most k exceptional blocks, membership disagrees with the representative on at most t/(2d) sites per block. If d exceeds (4m+1)(3k+5)((4m+6)(2m+1)+1)^(2m+1), some half-set of U has no saturated chain through F from empty to U with discrepancy at most t.
-/

open Finset
set_option maxHeartbeats 2000000 in

theorem balanced_chain_block_obstruction {α : Type} [DecidableEq α]
    (U R Z : Finset α) (F : Finset (Finset α))
    (d k t m : ℕ) (ht : 0 < t)
    (hd : (4*m+1)*((3*k+5)*((4*m+6)*(2*m+1)+1)^(2*m+1)) < d)
    (B : ℕ → Finset α) (r : ℕ → α)
    (dis : ∀ i < 2*d, ∀ j < 2*d, i ≠ j → Disjoint (B i) (B j))
    (sizes : ∀ i < 2*d, (B i).card = t)
    (rep : ∀ i < 2*d, r i ∈ B i)
    (parts : U = R ∪ (range (2*d)).biUnion B)
    (sep : Disjoint R ((range (2*d)).biUnion B))
    (hz : Z ⊆ R) (cz : 2*Z.card = R.card)
    (neutral : ∀ S ∈ F, (S ∩ R).card ≤ 2*(S ∩ Z).card + t ∧
      2*(S ∩ Z).card ≤ (S ∩ R).card + t)
    (sparse : ∀ S ∈ F, ∃ W : Finset (ℕ × ℕ), W.card ≤ m ∧
      ∀ i, i ∈ (range (2*d)).filter (fun j => r j ∈ S) ↔ ∃ p ∈ W, p.1 ≤ i ∧ i < p.2)
    (dense : ∀ S ∈ F, ∃ bad : Finset ℕ, bad.card ≤ k ∧
      ∀ i < 2*d, i ∉ bad → 2*d * ((B i).filter (fun x => ¬ (x ∈ S ↔ r i ∈ S))).card ≤ t) :
    ∃ Y ⊆ U, 2*Y.card = U.card ∧
      ¬ ∃ A : ℕ → Finset α, Monotone A ∧ A U.card = U ∧
        ∀ i, i ≤ U.card → A i ∈ F ∧ (A i).card = i ∧
          i ≤ 2*(A i ∩ Y).card + t ∧ 2*(A i ∩ Y).card ≤ i + t := by
  classical
  let J := range (2*d)
  obtain ⟨P,hp,cp,no⟩ := balanced_chain_interval_lower_bound m (3*k+5) d (by omega) hd
  have count (I : Finset ℕ) (hi : I ⊆ J) : (I.biUnion B).card = I.card * t := by
    rw [card_biUnion]
    · calc
        _ = ∑ _i ∈ I, t := sum_congr rfl (fun i h => sizes i (mem_range.mp (hi h)))
        _ = _ := by simp
    · intro i a j b ne
      exact dis i (mem_range.mp (hi a)) j (mem_range.mp (hi b)) ne
  have pb : P.biUnion B ⊆ J.biUnion B := by
    intro x hx
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hp hi,hit⟩
  have dp : Disjoint Z (P.biUnion B) := sep.mono hz pb
  have hr : Set.InjOn r ↑J := by
    intro i hi j hj he
    have a := mem_range.mp (show i ∈ J from hi)
    have b := mem_range.mp (show j ∈ J from hj)
    by_contra ne
    exact disjoint_left.mp (dis i a j b ne) (rep i a) (he.symm ▸ rep j b)
  refine ⟨Z ∪ P.biUnion B, ?_, ?_, ?_⟩
  · rw [parts]
    exact union_subset_union hz pb
  · have cu : U.card = R.card + (2*d)*t := by
      rw [parts,card_union_of_disjoint sep,count _ (Subset.refl J),card_range]
    rw [cu,card_union_of_disjoint dp,count P hp,cp,Nat.mul_add,← Nat.mul_assoc,cz]
  rintro ⟨A,ha,hend,h⟩
  have rend (j : ℕ) (hj : j < 2*d) : r j ∈ A U.card := by
    rw [hend,parts]
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,rep j hj⟩)
  obtain ⟨q,hq,qn,cq⟩ := balanced_chain_project_ranks A U.card (2*d) r hr ha
    (fun i hi => (h i hi).2.1) rend
  let T := fun i => J.filter (fun j => r j ∈ A (q i))
  apply no
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j hij x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,ha (hq hij) b⟩
  · exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; exact (cq _ le_rfl).ge)
  intro i hi
  let S := A (q i)
  obtain ⟨mem,cs,ds⟩ := h (q i) (qn i)
  obtain ⟨bad,small,good⟩ := dense S mem
  have err := balanced_chain_block_error (2*d) k t J B r (Subset.refl J) dis sizes S bad small good
  have errP := balanced_chain_block_error (2*d) k t P B r hp dis sizes S bad small good
  have cut : P.filter (fun j => r j ∈ S) = T i ∩ P := by
    ext x
    simp only [T,S,mem_inter,mem_filter]
    constructor
    · exact fun h => ⟨⟨hp h.1,h.2⟩,h.1⟩
    · exact fun h => ⟨h.2,h.1.2⟩
  dsimp only at err errP
  rw [cut] at errP
  have ct : (J.filter fun j => r j ∈ S).card = i := cq i hi
  rw [ct] at err
  have su : S ⊆ U := (show S ⊆ A U.card from ha (qn i)).trans (le_of_eq hend)
  have eq : (S ∩ R).card + (S ∩ J.biUnion B).card = q i := by
    have e : R ∪ J.biUnion B = U := parts.symm
    have dep : Disjoint (S ∩ R) (S ∩ J.biUnion B) := sep.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint dep,← inter_union_distrib_left,e,inter_eq_left.mpr su]
    exact cs
  change q i ≤ 2*(S ∩ (Z ∪ P.biUnion B)).card + t ∧
    2*(S ∩ (Z ∪ P.biUnion B)).card ≤ q i + t at ds
  rw [inter_union_distrib_left,card_union_of_disjoint
    (dp.mono inter_subset_right inter_subset_right)] at ds
  have n := neutral S mem
  refine ⟨cq i hi, ?_, ?_, sparse S mem⟩
  all_goals
    apply Nat.le_of_mul_le_mul_right _ ht
    simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at err errP ⊢
    omega

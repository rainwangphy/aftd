import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapInnerProjection
import AFTD.Kb.Tcs.KneserOverlapDeletionCount
import AFTD.Kb.Tcs.KneserOverlapTwoSidedCount
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_overlap_prefix_bridge

Topic: combinatorics   Node: bb9d57aaca62

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Projecting the single-prefix matching bound to the original two-color problem.

For positive natural k,s, let K consist of the k-subsets of the first 2k+s natural numbers. Let H,X be disjoint subfamilies with X intersecting. Let Y consist of members of K outside H disjoint from some member of X. Assume that for a given natural a<k, |H|+|X| is at most |Y| plus the number of members of K with prefix count on the first 2a+1 points greater than a or with prefix count plus s at most a. Then (2k+s) times the minimum of kneser_bipartite_miss_count k s b over naturals b<k is at most 2(k+s) times the number of k-sets outside H and X.
-/

open Finset in
theorem kneser_overlap_prefix_bridge {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (K : Finset (Finset ℕ)) (eq : K = (range (2*k+s)).powersetCard k)
    (H X : Finset (Finset ℕ)) (sub : H ∪ X ⊆ K)
    (dis : Disjoint H X) (xi : ∀ P ∈ X, ∀ Q ∈ X, ¬Disjoint P Q)
    (a : ℕ) (ha : a < k)
    (cut : H.card + X.card ≤ ((K \ H).filter fun Q => ∃ P ∈ X, Disjoint P Q).card +
      (K.filter fun P => a < (P ∩ range (2*a+1)).card ∨
          (P ∩ range (2*a+1)).card+s ≤ a).card) :
    (2*k+s) * ((range k).inf' (nonempty_range_iff.mpr hk.ne')
      (kneser_bipartite_miss_count k s)) ≤
        (2*(k+s)) * ((2*k+s).choose k - (H ∪ X).card) := by
  let m := (range k).inf' (nonempty_range_iff.mpr hk.ne') (kneser_bipartite_miss_count k s)
  let W := K \ (H ∪ X)
  let B := 2*(k-a)+s-1
  let M := ∑ i ∈ range (min s (a+1)), (2*a+1).choose (a-i) * B.choose (k-a+i)
  let J := ∑ i ∈ range s, (2*a).choose (a+i) * B.choose (k-a+i)
  have inner : m ≤ J := le_trans
    (inf'_le (kneser_bipartite_miss_count k s) (mem_range.mpr (by omega : a-1 < k)))
    (kneser_overlap_inner_projection hs a ha)
  have outer : m ≤ kneser_bipartite_miss_count k s a :=
    inf'_le (kneser_bipartite_miss_count k s) (mem_range.mpr ha)
  have low : (2*k+s)*m ≤ (k+s)*M := by
    calc
      _ = (2*a+1)*m+B*m := by rw [← add_mul,show 2*a+1+B=2*k+s by unfold B; omega]
      _ ≤ (2*a+1)*J+B*kneser_bipartite_miss_count k s a :=
        Nat.add_le_add (Nat.mul_le_mul_left _ inner) (Nat.mul_le_mul_left _ outer)
      _ = _ := kneser_overlap_deletion_count hs a ha
  have lim : ((K \ H).filter fun Q => ∃ P ∈ X, Disjoint P Q).card ≤ W.card := by
    apply card_le_card
    intro Q h
    obtain ⟨q,P,hp,d⟩ := mem_filter.mp h
    obtain ⟨qk,qh⟩ := mem_sdiff.mp q
    exact mem_sdiff.mpr ⟨qk,fun h' => xi _ hp Q ((mem_union.mp h').resolve_left qh) d⟩
  have cov : (K.filter fun P => a < (P ∩ range (2*a+1)).card ∨
          (P ∩ range (2*a+1)).card+s ≤ a).card + M = (2*k+s).choose k := by
    rw [eq]
    exact kneser_overlap_two_sided_count rfl hs a ha
  have cnt : W.card = (2*k+s).choose k - (H ∪ X).card := by
    unfold W
    rw [card_sdiff_of_subset sub,eq,card_powersetCard,card_range]
  have both : (H ∪ X).card ≤ (2*k+s).choose k := by
    rw [eq] at sub
    simpa using card_le_card sub
  have size := card_union_of_disjoint dis
  have bound : M ≤ 2*((2*k+s).choose k - (H ∪ X).card) := by omega
  exact low.trans ((Nat.mul_le_mul_left _ bound).trans_eq (by ring))

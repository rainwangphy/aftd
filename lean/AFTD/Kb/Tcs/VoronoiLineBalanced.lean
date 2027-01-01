import AFTD.Prelude

/-!
# voronoi_line_balanced

Topic: combinatorics   Node: 5423241529e1

Provenance: helper lemma. arXiv:2609.24936v1, Lemma 8. Single-site score version before padding.

If a multiset V of real voters has size less than (k+1)(B+1), some set of at most k first sites leaves every single reply with at most B strictly closer votes.
-/

open Classical in
theorem voronoi_line_balanced (k B : ℕ) (V : Multiset ℝ) (h : V.card < (k+1)*(B+1)) :
    ∃ P : Finset ℝ, P.card ≤ k ∧ ∀ q : ℝ,
      (V.filter (fun x => ∀ p ∈ P, |x-q| < |x-p|)).card ≤ B := by
  induction k generalizing V with
  | zero =>
    refine ⟨∅, by simp, fun q => (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_⟩
    simpa using h
  | succ k ih =>
    by_cases hs : V.card ≤ B
    · exact ⟨∅, by simp, fun q => (Multiset.card_le_card (Multiset.filter_le _ _)).trans hs⟩
    let L := V.sort (· ≤ ·)
    have hlen : L.length = V.card := Multiset.length_sort _
    have hB : B < L.length := by omega
    let a := L[B]
    let A := L.take B
    let D := L.drop (B+1)
    have hsplit : A ++ a :: D = L := by
      exact (congrArg (fun l => A ++ l) (List.drop_eq_getElem_cons hB).symm).trans
        (List.take_append_drop B L)
    have hsorted : (A ++ a :: D).Pairwise (· ≤ ·) := by
      rw [hsplit]
      exact Multiset.pairwise_sort _ _
    obtain ⟨_, hright, hleft⟩ := List.pairwise_append.mp hsorted
    have hV : V = (A : Multiset ℝ) + a ::ₘ (D : Multiset ℝ) := by
      rw [Multiset.cons_coe, Multiset.coe_add, hsplit]
      exact (Multiset.sort_eq _ _).symm
    have hA : (A : Multiset ℝ).card = B := by
      change (L.take B).length = B
      exact List.length_take.trans (min_eq_left hB.le)
    have hD : (D : Multiset ℝ).card < (k+1)*(B+1) := by
      change (L.drop (B+1)).length < _
      rw [List.length_drop, hlen]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨P,hP,hcap⟩ := ih D hD
    refine ⟨insert a P, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hP), ?_⟩
    intro q
    let W := fun x : ℝ => ∀ p ∈ insert a P, |x-q| < |x-p|
    have ha : ¬ W a := by
      intro hw
      have hh := hw a (Finset.mem_insert_self _ _)
      rw [sub_self, abs_zero] at hh
      exact (abs_nonneg _).not_gt hh
    change (V.filter W).card ≤ B
    rw [hV, Multiset.filter_add, Multiset.filter_cons_of_neg _ ha]
    rcases le_total q a with hq | hq
    · have hz : (D : Multiset ℝ).filter W = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro x hx hw
        have hax : a ≤ x := (List.pairwise_cons.mp hright).1 x (Multiset.mem_coe.mp hx)
        have hh := hw a (Finset.mem_insert_self _ _)
        rw [abs_of_nonneg (sub_nonneg.mpr (hq.trans hax)), abs_of_nonneg (sub_nonneg.mpr hax)] at hh
        exact (sub_le_sub_left hq x).not_gt hh
      rw [hz, add_zero]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hA.le
    · have hz : (A : Multiset ℝ).filter W = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro x hx hw
        have hxa : x ≤ a := hleft x (Multiset.mem_coe.mp hx) a (List.mem_cons_self ..)
        have hh := hw a (Finset.mem_insert_self _ _)
        rw [abs_of_nonpos (sub_nonpos.mpr (hxa.trans hq)), abs_of_nonpos (sub_nonpos.mpr hxa)] at hh
        exact (neg_le_neg (sub_le_sub_left hq x)).not_gt hh
      rw [hz, zero_add]
      refine le_trans (Multiset.card_le_card ?_) (hcap q)
      exact Multiset.monotone_filter_right _ fun x hx p hp => hx p (Finset.mem_insert_of_mem hp)

import AFTD.Prelude
import AFTD.Kb.Tcs.GossipSchedule
import AFTD.Kb.Tcs.GossipKnowledge
import AFTD.Kb.Tcs.GossipCompletes

/-!
# gossip_cut_count_bound

Topic: distributed   Node: fd277f0a0dfd

Provenance: formalization of a published result. Source: arXiv:2612.44551 Lemma 12

Let V be a finite set of terminals partitioned into two nonempty sets X and Y. In a T-round gossip schedule on V, suppose that in each round t in {1, ..., T}, at most beta calls connect an endpoint in X to an endpoint in Y. If gossip completes (every terminal in V learns the initial item of every other terminal in V), then |X| * |Y| <= beta * sum_{t=1}^T min(2^(t-1), |X|) * min(2^(T-t), |Y|).
-/

open Classical

def gossip_cut_count_bound_reverse_schedule {V : Type*} [Fintype V] {T : ℕ} (S : GossipSchedule V T) :
    GossipSchedule V T where
  calls := fun ⟨t, ht⟩ => S.calls ⟨T - 1 - t, by omega⟩
  is_matching := fun ⟨t, ht⟩ u v w h1 h2 => S.is_matching ⟨T - 1 - t, by omega⟩ h1 h2

lemma gossip_cut_count_bound_neighborFinset_card_le_one {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (t : Fin T) (v : V) :
    ((S.calls t).neighborFinset v).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  exact S.is_matching t ha hb

lemma gossip_cut_count_bound_knowledge_card_le_two_pow {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (t : ℕ) (v : V) :
    (gossip_knowledge S t v).card ≤ 2 ^ t := by
  induction' t with t ih generalizing v
  · simp [gossip_knowledge]
  · dsimp [gossip_knowledge]
    split_ifs with h
    · have h_union := Finset.card_union_le (gossip_knowledge S t v)
        (((S.calls ⟨t, h⟩).neighborFinset v).biUnion (gossip_knowledge S t))
      apply h_union.trans
      have h_bi : (((S.calls ⟨t, h⟩).neighborFinset v).biUnion (gossip_knowledge S t)).card ≤ 2 ^ t := by
        have h_match := gossip_cut_count_bound_neighborFinset_card_le_one S ⟨t, h⟩ v
        rcases Finset.eq_empty_or_nonempty ((S.calls ⟨t, h⟩).neighborFinset v) with h0 | ⟨w, hw⟩
        · rw [h0, Finset.biUnion_empty, Finset.card_empty]
          positivity
        · have hw_eq : (S.calls ⟨t, h⟩).neighborFinset v = {w} := by
            ext z; simp only [Finset.mem_singleton]
            constructor
            · intro hz; exact Finset.card_le_one_iff.mp h_match hz hw
            · rintro rfl; exact hw
          rw [hw_eq, Finset.singleton_biUnion]
          exact ih w
      have h_step : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by ring
      rw [← h_step]
      exact add_le_add (ih v) h_bi
    · have : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ t)
      exact (ih v).trans this

lemma gossip_cut_count_bound_card_inter_le_min {α : Type*} [DecidableEq α] (A B : Finset α) (n : ℕ)
    (hA : A.card ≤ n) : (A ∩ B).card ≤ min n B.card := by
  rw [le_min_iff]
  constructor
  · exact (Finset.card_le_card Finset.inter_subset_left).trans hA
  · exact Finset.card_le_card Finset.inter_subset_right

lemma gossip_cut_count_bound_knowledge_step_back {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (k : ℕ) (hk : k < T) (w : V) (x : V)
    (hx : x ∈ gossip_knowledge S (k + 1) w) :
    ∃ w' : V, x ∈ gossip_knowledge S k w' ∧ (w' = w ∨ (S.calls ⟨k, hk⟩).Adj w' w) := by
  dsimp [gossip_knowledge] at hx
  rw [dif_pos hk] at hx
  rw [Finset.mem_union] at hx
  rcases hx with h1 | h2
  · exact ⟨w, h1, Or.inl rfl⟩
  · rw [Finset.mem_biUnion] at h2
    obtain ⟨w', hw', hx'⟩ := h2
    rw [SimpleGraph.mem_neighborFinset] at hw'
    exact ⟨w', hx', Or.inr hw'.symm⟩

lemma gossip_cut_count_bound_knowledge_reverse_step {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (k : ℕ) (hk : k < T) (u v y : V)
    (hadj : u = v ∨ (S.calls ⟨k, hk⟩).Adj u v)
    (hy : y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - 1 - k) v) :
    y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - k) u := by
  have hm : T - k = (T - 1 - k) + 1 := by omega
  rw [hm]
  dsimp [gossip_knowledge]
  have h_bound : T - 1 - k < T := by omega
  rw [dif_pos h_bound]
  rw [Finset.mem_union]
  rcases hadj with rfl | hadj
  · left; exact hy
  · right
    rw [Finset.mem_biUnion]
    have h_call : (gossip_cut_count_bound_reverse_schedule S).calls ⟨T - 1 - k, h_bound⟩ = S.calls ⟨k, hk⟩ := by
      dsimp [gossip_cut_count_bound_reverse_schedule]
      congr 1
      ext
      dsimp
      omega
    refine ⟨v, ?_, hy⟩
    rw [SimpleGraph.mem_neighborFinset, h_call]
    exact hadj

lemma gossip_cut_count_bound_exists_step_back {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (x y : V) (m : ℕ) (hm : m < T) (w : V)
    (hx : x ∈ gossip_knowledge S (T - m) w)
    (hy : y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) m w) :
    ∃ w' : V, (w' = w ∨ (S.calls ⟨T - 1 - m, by omega⟩).Adj w' w) ∧
      x ∈ gossip_knowledge S (T - (m + 1)) w' ∧
      y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (m + 1) w' := by
  have hk : T - 1 - m < T := by omega
  have h_eq : T - m = (T - 1 - m) + 1 := by omega
  rw [h_eq] at hx
  obtain ⟨w', hx', hadj⟩ := gossip_cut_count_bound_knowledge_step_back S (T - 1 - m) hk w x hx
  have h_idx : T - (m + 1) = T - 1 - m := by omega
  rw [h_idx]
  refine ⟨w', hadj, hx', ?_⟩
  have hy' := gossip_cut_count_bound_knowledge_reverse_step S (T - 1 - m) hk w' w y
  have h_rev_idx : T - 1 - (T - 1 - m) = m := by omega
  have h_rev_idx2 : T - (T - 1 - m) = m + 1 := by omega
  rw [h_rev_idx] at hy'
  rw [← h_rev_idx2]
  exact hy' hadj hy

lemma gossip_cut_count_bound_exists_crossing_call {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (S : GossipSchedule V T) (X Y : Finset V) (h_disj : Disjoint X Y) (h_part : X ∪ Y = Finset.univ)
    (x y : V) (hx_in : x ∈ X) (hy_in : y ∈ Y)
    (h_know : x ∈ gossip_knowledge S T y) :
    ∃ (t : ℕ) (ht : t ∈ Finset.Icc 1 T),
      ∃ (u v : V), (u, v) ∈ (S.calls ⟨t - 1, by
        have : t ≤ T := (Finset.mem_Icc.mp ht).2
        have : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        omega⟩).interedges X Y ∧
      x ∈ gossip_knowledge S (t - 1) u ∧
      y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - t) v := by
  have H : ∀ (k : ℕ) (m : ℕ) (w : V), k = T - m → m ≤ T →
      w ∈ Y →
      x ∈ gossip_knowledge S (T - m) w →
      y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) m w →
      ∃ (t : ℕ) (ht : t ∈ Finset.Icc 1 T),
        ∃ (u v : V), ∃ (h_lt : t - 1 < T),
          (u, v) ∈ (S.calls ⟨t - 1, h_lt⟩).interedges X Y ∧
          x ∈ gossip_knowledge S (t - 1) u ∧
          y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - t) v := by
    intro k
    induction' k with k ih
    · intro m w hk hm hw_in hx_w hy_w
      have hm_eq : m = T := by omega
      have h_zero : T - m = 0 := by omega
      rw [h_zero] at hx_w
      dsimp [gossip_knowledge] at hx_w
      have hw_eq : x = w := Finset.mem_singleton.mp hx_w
      have hx_in_Y : x ∈ Y := hw_eq.symm ▸ hw_in
      exact False.elim (Finset.disjoint_iff_ne.mp h_disj x hx_in x hx_in_Y rfl)
    · intro m w hk hm hw_in hx_w hy_w
      have hm_lt : m < T := by omega
      obtain ⟨w', hadj, hx_w', hy_w'⟩ := gossip_cut_count_bound_exists_step_back S x y m hm_lt w hx_w hy_w
      have h_cases : w' ∈ X ∨ w' ∈ Y := by
        have : w' ∈ Finset.univ := Finset.mem_univ w'
        rw [← h_part] at this
        exact Finset.mem_union.mp this
      rcases h_cases with hw'_in_X | hw'_in_Y
      · have h_ne : w' ≠ w := by
          intro h_eq
          exact Finset.disjoint_iff_ne.mp h_disj w' hw'_in_X w hw_in h_eq
        rcases hadj with rfl | hadj
        · exact False.elim (h_ne rfl)
        · refine ⟨T - m, ?_, w', w, by omega, ?_, ?_, ?_⟩
          · rw [Finset.mem_Icc]; omega
          · rw [SimpleGraph.mk_mem_interedges_iff]
            have h_call_eq : (S.calls ⟨T - 1 - m, by omega⟩) = (S.calls ⟨T - m - 1, by omega⟩) := by
              congr 1; ext; dsimp; omega
            rw [← h_call_eq]
            exact ⟨hw'_in_X, hw_in, hadj⟩
          · have : T - m - 1 = T - (m + 1) := by omega
            rwa [this]
          · have : T - (T - m) = m := by omega
            rwa [this]
      · apply ih (m + 1) w' (by omega) (by omega) hw'_in_Y hx_w' hy_w'
  have hy0 : y ∈ gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) 0 y := by
    dsimp [gossip_knowledge]; exact Finset.mem_singleton_self y
  have h_know' : x ∈ gossip_knowledge S (T - 0) y := by
    have : T - 0 = T := by omega
    rwa [this]
  obtain ⟨t, ht, u, v, h_lt, hedge, hx_u, hy_v⟩ := H T 0 y (by omega) (by omega) hy_in h_know' hy0
  exact ⟨t, ht, u, v, hedge, hx_u, hy_v⟩

/-- Cut count bound for information exchange in gossip protocols (arXiv:2612.44551 Lemma 12). -/
theorem gossip_cut_count_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : ℕ) (S : GossipSchedule V T)
    (X Y : Finset V) (h_disj : Disjoint X Y) (h_part : X ∪ Y = Finset.univ)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (β : ℕ) (h_cut : ∀ t : Fin T, open Classical in ((S.calls t).interedges X Y).card ≤ β)
    (h_gossip : gossip_completes S) :
    X.card * Y.card ≤ β * ∑ t ∈ Finset.Icc 1 T, min (2 ^ (t - 1)) X.card * min (2 ^ (T - t)) Y.card := by
  let F (t : ℕ) : Finset (V × V) :=
    if ht : t - 1 < T then
      ((S.calls ⟨t - 1, ht⟩).interedges X Y).biUnion fun e =>
        (gossip_knowledge S (t - 1) e.1 ∩ X) ×ˢ
        (gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - t) e.2 ∩ Y)
    else ∅
  have h_subset : X ×ˢ Y ⊆ (Finset.Icc 1 T).biUnion F := by
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_product] at hxy
    obtain ⟨hx, hy⟩ := hxy
    have h_know : x ∈ gossip_knowledge S T y := by
      rw [h_gossip y]
      exact Finset.mem_univ x
    obtain ⟨t, ht, u, v, hedge, hx_u, hy_v⟩ :=
      gossip_cut_count_bound_exists_crossing_call S X Y h_disj h_part x y hx hy h_know
    rw [Finset.mem_biUnion]
    refine ⟨t, ht, ?_⟩
    dsimp [F]
    have ht_lt : t - 1 < T := by
      have : t ≤ T := (Finset.mem_Icc.mp ht).2
      have : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      omega
    rw [dif_pos ht_lt]
    rw [Finset.mem_biUnion]
    refine ⟨(u, v), hedge, ?_⟩
    rw [Finset.mem_product, Finset.mem_inter, Finset.mem_inter]
    exact ⟨⟨hx_u, hx⟩, ⟨hy_v, hy⟩⟩
  have h_card_prod : (X ×ˢ Y).card = X.card * Y.card := Finset.card_product X Y
  rw [← h_card_prod]
  apply (Finset.card_le_card h_subset).trans
  apply Finset.card_biUnion_le.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  dsimp [F]
  have ht_lt : t - 1 < T := by
    have : t ≤ T := (Finset.mem_Icc.mp ht).2
    have : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    omega
  rw [dif_pos ht_lt]
  apply Finset.card_biUnion_le.trans
  have h_term_le : ∀ e ∈ (S.calls ⟨t - 1, ht_lt⟩).interedges X Y,
      ((gossip_knowledge S (t - 1) e.1 ∩ X) ×ˢ
       (gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - t) e.2 ∩ Y)).card ≤
      min (2 ^ (t - 1)) X.card * min (2 ^ (T - t)) Y.card := by
    intro e he
    rw [Finset.card_product]
    have h1 := gossip_cut_count_bound_card_inter_le_min (gossip_knowledge S (t - 1) e.1) X (2 ^ (t - 1))
      (gossip_cut_count_bound_knowledge_card_le_two_pow S (t - 1) e.1)
    have h2 := gossip_cut_count_bound_card_inter_le_min
      (gossip_knowledge (gossip_cut_count_bound_reverse_schedule S) (T - t) e.2) Y (2 ^ (T - t))
      (gossip_cut_count_bound_knowledge_card_le_two_pow (gossip_cut_count_bound_reverse_schedule S) (T - t) e.2)
    exact Nat.mul_le_mul h1 h2
  have h_sum_le := Finset.sum_le_card_nsmul ((S.calls ⟨t - 1, ht_lt⟩).interedges X Y) _ _ h_term_le
  rw [nsmul_eq_mul] at h_sum_le
  apply h_sum_le.trans
  have h_cut_t := h_cut ⟨t - 1, ht_lt⟩
  exact Nat.mul_le_mul_right _ h_cut_t

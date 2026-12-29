import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130PathIntervalFirstHit
import AFTD.Kb.Tcs.Op2130PathCrossingIntervalCount
import AFTD.Kb.Tcs.ForestCarpoolMaximumFibonacciTail
import AFTD.Kb.Tcs.ForestCarpoolFinalDiscrepancy
import AFTD.Kb.Tcs.ForestCarpoolComponentCoinLocality
import AFTD.Kb.Tcs.CarpoolGreedyTailProbability
import AFTD.Kb.Tcs.CarpoolGreedyTailCount
import AFTD.Kb.Tcs.CarpoolMaxDiscrepancy
import AFTD.Kb.Tcs.CarpoolGreedyOrientations
import AFTD.Kb.Tcs.CarpoolEdgeCrosses

/-!
# op_2130_path_interval_tail_reduction

Topic: online_algorithms   Node: 26b8e4222c5d

Provenance: helper lemma. OP-2130, first crossing of a quadratic interval bound for greedy path requests. Related backward witness argument in arXiv:2611.00388, Section 4.

Fix n and K ≥ 1. Suppose every fixed path schedule on n vertices gives probability at most p ≥ 0 that a specified K-vertex interval has absolute terminal mass at least K². Then on any such schedule of length T, the probability that any vertex at any prefix reaches absolute discrepancy D ≥ 2K − 1 is at most 2Tp.
-/

theorem op_2130_path_interval_tail_reduction (n K : ℕ) (hK : 1 ≤ K) (p : ℝ) (hp : 0 ≤ p)
    (htail : ∀ (es : List (Fin n × Fin n)),
      (∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2) →
      ∀ I : Finset (Fin n), I.card = K →
      (∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I) →
      ((Finset.univ.filter (fun r : Fin es.length → Bool =>
        (K : ℤ) ^ 2 ≤ |∑ i ∈ I, forest_carpool_final_discrepancy n es r i|)).card : ℝ) /
          (2 : ℝ) ^ es.length ≤ p)
    (edges : List (Fin n × Fin n))
    (hpath : ∀ e ∈ edges, (SimpleGraph.pathGraph n).Adj e.1 e.2)
    (D : ℕ) (hD : 2 * K ≤ D + 1) :
    carpool_greedy_tail_probability n edges D ≤ 2 * (edges.length : ℝ) * p := by
  classical
  open ForestCarpoolLocal ForestCarpoolMax in
  have helper_bound : ∀ (j : Fin edges.length) (I : Finset (Fin n))
      (hIcard : I.card = K)
      (hIint : ∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I),
      let ev_j_I := Finset.univ.filter (fun r : Fin edges.length → Bool =>
        (K : ℤ) ^ 2 ≤ |∑ v ∈ I,
          G n (edges.take (j.val + 1)) ((List.ofFn r).take (j.val + 1))
            (fun _ => 0) v|)
      ((ev_j_I.card : ℝ) ≤ p * (2 : ℝ) ^ edges.length) := by
    intro j I hIcard hIint ev_j_I
    set t := (edges.take (j.val + 1)).length with ht_def
    have ht : t ≤ edges.length := by
      rw [ht_def, List.length_take]
      exact min_le_right _ _
    let P : (Fin t → Bool) → Prop := fun r' =>
      (K : ℤ) ^ 2 ≤ |∑ v ∈ I, forest_carpool_final_discrepancy n (edges.take (j.val + 1)) r' v|
    have htake : ∀ r : Fin edges.length → Bool,
        (List.ofFn r).take (j.val + 1) =
          List.ofFn (fun i : Fin (edges.take (j.val + 1)).length =>
            r ⟨i.val, i.is_lt.trans_le (by rw [List.length_take]; exact min_le_right _ _)⟩) := by
      intro r
      have hj : j.val + 1 ≤ edges.length := j.2
      apply List.ext_getElem
      · simp [hj]
      · intro i h1 h2
        rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hG : ∀ r : Fin edges.length → Bool,
        G n (edges.take (j.val + 1))
          ((List.ofFn r).take (j.val + 1)) (fun _ => 0) =
        forest_carpool_final_discrepancy n (edges.take (j.val + 1))
          (fun i : Fin t => r ⟨i.val, i.is_lt.trans_le ht⟩) := by
      intro r
      rw [htake]
      rw [final_eq]
    have heq : ev_j_I = (Finset.univ.filter (fun r : Fin edges.length → Bool =>
        P (fun i : Fin t => r ⟨i.val, i.is_lt.trans_le ht⟩))) := by
      apply Finset.filter_congr
      intro r _
      simp only [hG, P]
    have hcard : ev_j_I.card = (Finset.filter P Finset.univ).card * 2 ^ (edges.length - t) := by
      rw [heq]
      exact marginal t edges.length ht P
    have hpath_take : ∀ e ∈ edges.take (j.val + 1), (SimpleGraph.pathGraph n).Adj e.1 e.2 := by
      intro e he
      exact hpath e (List.mem_of_mem_take he)
    have htail_res := htail (edges.take (j.val + 1)) hpath_take I hIcard hIint
    change ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ t ≤ p at htail_res
    have h2 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hc : ((Finset.univ.filter P).card : ℝ) ≤ p * (2 : ℝ) ^ t := (div_le_iff₀ h2).mp htail_res
    rw [hcard]
    push_cast
    calc ((Finset.filter P Finset.univ).card : ℝ) * (2 : ℝ) ^ (edges.length - t)
      _ ≤ (p * (2 : ℝ) ^ t) * (2 : ℝ) ^ (edges.length - t) := by
        gcongr
      _ = p * ((2 : ℝ) ^ t * (2 : ℝ) ^ (edges.length - t)) := by ring
      _ = p * (2 : ℝ) ^ (t + (edges.length - t)) := by rw [← pow_add]
      _ = p * (2 : ℝ) ^ edges.length := by rw [Nat.add_sub_of_le ht]
  set T := edges.length with hT
  let F : Fin T → Finset (Finset (Fin n)) := fun j =>
    Finset.univ.filter (fun I =>
      I.card = K ∧
      (∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I) ∧
      carpool_edge_crosses edges[j].1 edges[j].2 I)
  let ev : Fin T → Finset (Fin n) → Finset (Fin T → Bool) := fun j I =>
    Finset.univ.filter (fun r =>
      (K : ℤ) ^ 2 ≤ |∑ v ∈ I,
        G n (edges.take (j.val + 1)) ((List.ofFn r).take (j.val + 1))
          (fun _ => 0) v|)
  let S : Finset (Fin T → Bool) :=
    Finset.univ.filter (fun r =>
      D ≤ carpool_max_discrepancy n edges (carpool_greedy_orientations n edges (List.ofFn r)))
  have hsub : S ⊆ Finset.univ.biUnion (fun j : Fin T => (F j).biUnion (fun I => ev j I)) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨j, I, hIcard, hIint, hIcross, hIge⟩ :=
      op_2130_path_interval_first_hit edges hpath r D K hK hD hr
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨I, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ I, hIcard, hIint, hIcross⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ r, hIge⟩
  have hFcard : ∀ j : Fin T, (F j).card ≤ 2 := by
    intro j
    have hmem : edges[j] ∈ edges := List.getElem_mem j.2
    have hadj := hpath edges[j] hmem
    apply op_2130_path_crossing_interval_count K edges[j].1 edges[j].2 hadj
    intro I hI
    rw [Finset.mem_filter] at hI
    exact hI.2
  have hevbound : ∀ (j : Fin T) (I : Finset (Fin n)), I ∈ F j →
      ((ev j I).card : ℝ) ≤ p * (2 : ℝ) ^ T := by
    intro j I hI
    rw [Finset.mem_filter] at hI
    exact helper_bound j I hI.2.1 hI.2.2.1
  have hjbound : ∀ j : Fin T, (((F j).biUnion (fun I => ev j I)).card : ℝ) ≤
      2 * (p * (2 : ℝ) ^ T) := by
    intro j
    have hF2 : ((F j).card : ℝ) ≤ 2 := by exact_mod_cast hFcard j
    have hp2 : 0 ≤ p * (2 : ℝ) ^ T := by positivity
    calc (((F j).biUnion (fun I => ev j I)).card : ℝ)
      _ ≤ ((∑ I ∈ F j, (ev j I).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ = ∑ I ∈ F j, ((ev j I).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ I ∈ F j, (p * (2 : ℝ) ^ T) :=
        Finset.sum_le_sum (fun I hI => hevbound j I hI)
      _ = (F j).card * (p * (2 : ℝ) ^ T) := by simp
      _ ≤ 2 * (p * (2 : ℝ) ^ T) := by nlinarith
  have hSbound : (S.card : ℝ) ≤ (T : ℝ) * (2 * (p * (2 : ℝ) ^ T)) := by
    calc (S.card : ℝ)
      _ ≤ ((Finset.univ.biUnion (fun j : Fin T => (F j).biUnion (fun I => ev j I))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((∑ j : Fin T, ((F j).biUnion (fun I => ev j I)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ = ∑ j : Fin T, (((F j).biUnion (fun I => ev j I)).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ j : Fin T, 2 * (p * (2 : ℝ) ^ T) :=
        Finset.sum_le_sum (fun j _ => hjbound j)
      _ = (T : ℝ) * (2 * (p * (2 : ℝ) ^ T)) := by simp
  unfold carpool_greedy_tail_probability carpool_greedy_tail_count
  change (S.card : ℝ) / (2 : ℝ) ^ T ≤ 2 * (T : ℝ) * p
  have h2T : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  rw [div_le_iff₀ h2T]
  calc (S.card : ℝ)
    _ ≤ (T : ℝ) * (2 * (p * (2 : ℝ) ^ T)) := hSbound
    _ = 2 * (T : ℝ) * p * (2 : ℝ) ^ T := by ring

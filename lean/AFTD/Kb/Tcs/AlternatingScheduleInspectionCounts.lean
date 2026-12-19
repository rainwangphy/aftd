import AFTD.Prelude
import AFTD.Kb.Tcs.IsMAlternatingSchedule
import AFTD.Kb.Tcs.Order

/-!
# alternating_schedule_inspection_counts

Topic: data_structures   Node: b6be3cd0a8bc

Provenance: helper lemma. arXiv:2612.27990, Lemma 2 proof step 1

In an m-alternating schedule σ on a d-regular bipartite graph H with parts L and R and d > 0, m ≥ 1, every vertex u ∈ L appears exactly m - 1 times in σ, and every vertex v ∈ R appears exactly m times in σ.
-/

lemma alternating_schedule_inspection_counts_helper_flatten_replicate
    {V : Type*} (k : ℕ) (u : V) :
    (List.replicate k [u]).flatten = List.replicate k u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, ih]

lemma alternating_schedule_inspection_counts_helper_filter_u
    {V : Type*} [DecidableEq V] (m : ℕ) (u v : V) (huv : u ≠ v) :
    List.filter (fun x => decide (x = u)) ((List.replicate (m - 1) [v, u]).flatten ++ [v]) =
    List.replicate (m - 1) u := by
  rw [List.filter_append, List.filter_flatten, List.map_replicate]
  have h1 : List.filter (fun x => decide (x = u)) [v, u] = [u] := by
    simp [huv.symm]
  have h2 : List.filter (fun x => decide (x = u)) [v] = [] := by
    simp [huv.symm]
  rw [h1, h2, alternating_schedule_inspection_counts_helper_flatten_replicate, List.append_nil]

lemma alternating_schedule_inspection_counts_helper_filter_v
    {V : Type*} [DecidableEq V] (m : ℕ) (u v : V) (huv : u ≠ v) :
    List.filter (fun x => decide (x = v)) ((List.replicate (m - 1) [v, u]).flatten ++ [v]) =
    List.replicate (m - 1) v ++ [v] := by
  rw [List.filter_append, List.filter_flatten, List.map_replicate]
  have h1 : List.filter (fun x => decide (x = v)) [v, u] = [v] := by
    simp [huv]
  have h2 : List.filter (fun x => decide (x = v)) [v] = [v] := by
    simp
  rw [h1, h2, alternating_schedule_inspection_counts_helper_flatten_replicate]

lemma alternating_schedule_inspection_counts_helper_filter_filter_u
    {V : Type*} [DecidableEq V] (σ : List V) (u v : V) :
    List.filter (fun x => decide (x = u)) (List.filter (fun x => decide (x = u ∨ x = v)) σ) =
    List.filter (fun x => decide (x = u)) σ := by
  rw [List.filter_filter]
  congr 1
  ext x
  by_cases h : x = u
  · simp [h]
  · simp [h]

lemma alternating_schedule_inspection_counts_helper_filter_filter_v
    {V : Type*} [DecidableEq V] (σ : List V) (u v : V) :
    List.filter (fun x => decide (x = v)) (List.filter (fun x => decide (x = u ∨ x = v)) σ) =
    List.filter (fun x => decide (x = v)) σ := by
  rw [List.filter_filter]
  congr 1
  ext x
  by_cases h : x = v
  · simp [h]
  · simp [h]

/-- In an m-alternating schedule on a d-regular bipartite graph, each vertex in L is inspected m - 1 times and each vertex in R is inspected m times. -/
lemma alternating_schedule_inspection_counts {V : Type*} [DecidableEq V] [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Finset V) (d : ℕ) (hd : 0 < d) (m : ℕ) (hm : 1 ≤ m)
    (h_bip : H.IsBipartiteWith (L : Set V) (R : Set V))
    (h_reg : H.IsRegularOfDegree d)
    (σ : List V) (h_alt : is_m_alternating_schedule H L R m σ) :
    (∀ u ∈ L, (σ.filter (· = u)).length = m - 1) ∧
    (∀ v ∈ R, (σ.filter (· = v)).length = m) := by
  constructor
  · intro u hu
    have hdeg : H.degree u = d := h_reg u
    have hpos : 0 < (H.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      exact hd
    have hne : (H.neighborFinset u).Nonempty := Finset.card_pos.mp hpos
    rcases hne with ⟨v, hv⟩
    rw [SimpleGraph.mem_neighborFinset] at hv
    have h_adj := h_bip.mem_of_adj hv
    have h_disj := h_bip.disjoint
    have hu_set : (u : V) ∈ (L : Set V) := Finset.mem_coe.mpr hu
    have hv_R : v ∈ R := by
      rcases h_adj with (⟨hu_L, hv_R⟩ | ⟨hu_R, hv_L⟩)
      · exact Finset.mem_coe.mp hv_R
      · exfalso; exact Set.disjoint_left.mp h_disj hu_set hu_R
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp h_disj hu_set (Finset.mem_coe.mpr hv_R)
    have h_sub := h_alt.2 hu hv_R hv
    have h_filt := congr_arg (List.filter (fun x => decide (x = u))) h_sub
    rw [alternating_schedule_inspection_counts_helper_filter_filter_u,
        alternating_schedule_inspection_counts_helper_filter_u m u v huv] at h_filt
    change (List.filter (fun x => decide (x = u)) σ).length = m - 1
    rw [h_filt, List.length_replicate]
  · intro v hv
    have hdeg : H.degree v = d := h_reg v
    have hpos : 0 < (H.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      exact hd
    have hne : (H.neighborFinset v).Nonempty := Finset.card_pos.mp hpos
    rcases hne with ⟨u, hu⟩
    rw [SimpleGraph.mem_neighborFinset] at hu
    have h_adj := h_bip.mem_of_adj hu
    have h_disj := h_bip.disjoint
    have hv_set : (v : V) ∈ (R : Set V) := Finset.mem_coe.mpr hv
    have hu_L : u ∈ L := by
      rcases h_adj with (⟨hv_L, hu_R⟩ | ⟨hv_R, hu_L⟩)
      · exfalso; exact Set.disjoint_right.mp h_disj hv_set hv_L
      · exact Finset.mem_coe.mp hu_L
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_right.mp h_disj hv_set (Finset.mem_coe.mpr hu_L)
    have h_sub := h_alt.2 hu_L hv hu.symm
    have h_filt := congr_arg (List.filter (fun x => decide (x = v))) h_sub
    rw [alternating_schedule_inspection_counts_helper_filter_filter_v,
        alternating_schedule_inspection_counts_helper_filter_v m u v huv] at h_filt
    change (List.filter (fun x => decide (x = v)) σ).length = m
    rw [h_filt, List.length_append, List.length_replicate, List.length_singleton]
    omega

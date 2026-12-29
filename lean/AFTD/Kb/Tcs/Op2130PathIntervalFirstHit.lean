import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130PathIntervalBarrierStep
import AFTD.Kb.Tcs.ForestCarpoolMaximumFibonacciTail
import AFTD.Kb.Tcs.ForestCarpoolComponentCoinLocality
import AFTD.Kb.Tcs.CarpoolEdgeCrosses
import AFTD.Kb.Tcs.CarpoolMaxDiscrepancy
import AFTD.Kb.Tcs.CarpoolGreedyOrientations
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CarpoolStep
import AFTD.Kb.Tcs.MaxVertexDiscrepancy

/-!
# op_2130_path_interval_first_hit

Topic: online_algorithms   Node: 2ab8fb7700a4

Provenance: helper lemma. OP-2130, first crossing of a quadratic interval bound for greedy path requests. Related backward witness argument in arXiv:2611.00388, Section 4.

For 1 ≤ K and 2K − 1 ≤ D, reaching absolute discrepancy D anywhere forces a prefix ending in a request that crosses a K-vertex interval whose absolute discrepancy sum at the end of that prefix is at least K².
-/

theorem op_2130_path_interval_first_hit {n : ℕ} (es : List (Fin n × Fin n))
    (hpath : ∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2)
    (r : Fin es.length → Bool) (D K : ℕ) (hK : 1 ≤ K) (hD : 2 * K ≤ D + 1)
    (hhit : D ≤ carpool_max_discrepancy n es (carpool_greedy_orientations n es (List.ofFn r))) :
    ∃ j : Fin es.length, ∃ I : Finset (Fin n),
      I.card = K ∧
      (∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I) ∧
      carpool_edge_crosses es[j].1 es[j].2 I ∧
      (K : ℤ) ^ 2 ≤ |∑ v ∈ I,
        ForestCarpoolLocal.G n (es.take (j.val + 1)) ((List.ofFn r).take (j.val + 1))
          (fun _ => 0) v| := by
  classical
  have hD1 : 1 ≤ D := by omega
  have h_exist_t : ∃ (i : ℕ), i ≤ es.length ∧ ∃ (w : Fin n),
      D ≤ (ForestCarpoolLocal.G n (es.take i) ((List.ofFn r).take i) (fun _ => 0) w).natAbs := by
    unfold carpool_max_discrepancy carpool_discrepancies carpool_greedy_orientations at hhit
    rcases ForestCarpoolMax.foldl_max_le D _ 0 hhit with h0 | ⟨x, hx, hDx⟩
    · omega
    obtain ⟨dv, hdv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdv
    rw [List.getElem_scanl, ForestCarpoolMax.take_zip_aux, ForestCarpoolMax.foldl_aux] at hDx
    unfold max_vertex_discrepancy at hDx
    obtain ⟨w, _, hw⟩ := (Finset.le_sup_iff (lt_of_lt_of_le (by decide : (⊥ : ℕ) < 1) hD1)).mp hDx
    have hilen : i ≤ es.length := by
      simp [List.length_scanl] at hi; omega
    exact ⟨i, hilen, w, hw⟩
  obtain ⟨i0, hi0_le, w0, hw0⟩ := h_exist_t
  let P : ℕ → Prop := fun t =>
    ∃ I : Finset (Fin n),
      (∀ x y z : Fin n, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I) ∧
      1 ≤ I.card ∧ I.card ≤ K ∧
      (I.card : ℤ) * (2 * (K : ℤ) - I.card) ≤
        |∑ v ∈ I, ForestCarpoolLocal.G n (es.take t) ((List.ofFn r).take t) (fun _ => 0) v|
  have hPi0 : P i0 := by
    refine ⟨{w0}, ?_, ?_, ?_, ?_⟩
    · intro x y z hx hz hxy hyz
      simp only [Finset.mem_singleton] at hx hz ⊢
      subst hx hz
      exact le_antisymm hyz hxy
    · simp
    · simpa using hK
    · simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have : (2 * (K : ℤ) - 1) ≤ (D : ℤ) := by omega
      have hw' : (D : ℤ) ≤ |ForestCarpoolLocal.G n (es.take i0) ((List.ofFn r).take i0) (fun _ => 0) w0| := by
        have h_cast : (D : ℤ) ≤ ((ForestCarpoolLocal.G n (es.take i0) ((List.ofFn r).take i0) (fun _ => 0) w0).natAbs : ℤ) :=
          Nat.cast_le.mpr hw0
        rw [Int.natCast_natAbs] at h_cast
        exact h_cast
      linarith
  have hP_ex : ∃ t, P t := ⟨i0, hPi0⟩
  let m := Nat.find hP_ex
  have hmP : P m := Nat.find_spec hP_ex
  have hm_min : ∀ k < m, ¬ P k := fun k hk => Nat.find_min hP_ex hk
  have hm_pos : 0 < m := by
    by_contra hle
    have hm0 : m = 0 := by omega
    have hP0 : P 0 := hm0 ▸ hmP
    rcases hP0 with ⟨I, _, h1, hK_le, hhit0⟩
    rw [List.take_zero, List.take_zero, ForestCarpoolMax.G_nil] at hhit0
    simp only [Finset.sum_const_zero, abs_zero] at hhit0
    have hk : 1 ≤ (I.card : ℤ) := by omega
    have hpos : 0 < (I.card : ℤ) * (2 * (K : ℤ) - I.card) := by
      have : 0 < (I.card : ℤ) := by omega
      have : 0 < 2 * (K : ℤ) - I.card := by omega
      nlinarith
    linarith
  have hm_le : m ≤ es.length := (Nat.find_le hPi0).trans hi0_le
  let j_val := m - 1
  have hj_val_lt : j_val < es.length := by omega
  let j : Fin es.length := ⟨j_val, hj_val_lt⟩
  have hj_succ : j.val + 1 = m := by
    dsimp [j, j_val]
    omega
  rcases hmP with ⟨I, hI_int, hI1, hIK, hI_hit⟩
  have hj : j.val < es.length := j.isLt
  have hjr : j.val < (List.ofFn r).length := by simp [hj]
  have hes : es.take (j.val + 1) = es.take j.val ++ [es[j.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hcs : (List.ofFn r).take (j.val + 1) = (List.ofFn r).take j.val ++ [r j] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hjr]
    simp
  have hG_step : ForestCarpoolLocal.G n (es.take (j.val + 1)) ((List.ofFn r).take (j.val + 1)) (fun _ => 0) =
      carpool_step n (ForestCarpoolLocal.G n (es.take j.val) ((List.ofFn r).take j.val) (fun _ => 0))
        es[j] (ForestCarpoolLocal.gbit (ForestCarpoolLocal.G n (es.take j.val) ((List.ofFn r).take j.val) (fun _ => 0)) es[j] (r j)) := by
    rw [hes, hcs]
    have hlen : ((List.ofFn r).take j.val).length = (es.take j.val).length := by simp
    exact ForestCarpoolMax.G_append' n es[j.val] (r j) (es.take j.val) ((List.ofFn r).take j.val) (fun _ => 0) hlen
  let d := ForestCarpoolLocal.G n (es.take j.val) ((List.ofFn r).take j.val) (fun _ => 0)
  have hprev : ∀ J : Finset (Fin n),
      (∀ x y z : Fin n, x ∈ J → z ∈ J → x ≤ y → y ≤ z → y ∈ J) →
      1 ≤ J.card → J.card ≤ K →
      |∑ v ∈ J, d v| < (J.card : ℤ) * (2 * (K : ℤ) - J.card) := by
    intro J hJ_int hJ1 hJK
    have h_lt : j.val < m := by
      dsimp [j, j_val]
      omega
    have hnotP := hm_min j.val h_lt
    by_contra! hge
    exact hnotP ⟨J, hJ_int, hJ1, hJK, hge⟩
  have he_adj : (SimpleGraph.pathGraph n).Adj es[j].1 es[j].2 :=
    hpath es[j] (List.getElem_mem j.isLt)
  have hI_hit' : (I.card : ℤ) * (2 * (K : ℤ) - I.card) ≤
      |∑ v ∈ I, carpool_step n d es[j] (ForestCarpoolLocal.gbit d es[j] (r j)) v| := by
    rw [← hG_step, hj_succ]
    exact hI_hit
  obtain ⟨hI_card, hI_cross⟩ :=
    op_2130_path_interval_barrier_step K d es[j] he_adj (r j) hprev I hI_int hI1 hIK hI_hit'
  refine ⟨j, I, hI_card, hI_int, hI_cross, ?_⟩
  rw [hj_succ]
  have hK_eq : (K : ℤ) ^ 2 = (I.card : ℤ) * (2 * (K : ℤ) - I.card) := by
    rw [hI_card]
    ring
  rw [hK_eq]
  exact hI_hit

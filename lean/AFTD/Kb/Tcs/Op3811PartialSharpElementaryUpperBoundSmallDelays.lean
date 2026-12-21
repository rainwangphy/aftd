import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3811PartialElementaryUpperBoundSmallDelays
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# op_3811_partial_sharp_elementary_upper_bound_small_delays

Topic: graphs   Node: 7b55c48fe414

Provenance: formalization of a published result. Source: arXiv:2612.24508 Theorem 1.4(a)

Let G be any finite connected simple graph on vertex type V, and let w : V → ℕ+ be vertex transmission delays with maximum delay w_max ∈ {2, 3, 4} (so w v ≤ w_max for all v). Then the vertex-weighted burning number satisfies bw(G) ≤ ⌈(√(8n · w_max + w_max²) - w_max) / 2⌉, where n = |V|.
-/

private lemma op_3811_partial_sharp_elementary_upper_bound_small_delays_sum_blocks
    (W q : ℕ) (hW : 0 < W) :
    2 * (∑ j ∈ Finset.range (q * W), (j / W + 1)) = W * q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul q W, Finset.sum_range_add]
      have hinner : ∑ x ∈ Finset.range W, ((q * W + x) / W + 1) = W * (q + 1) := by
        calc
          ∑ x ∈ Finset.range W, ((q * W + x) / W + 1)
              = ∑ x ∈ Finset.range W, (q + 1) := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                have hxW : x < W := Finset.mem_range.mp hx
                have hdiv : (q * W + x) / W = q := by
                  rw [show q * W + x = x + W * q by rw [Nat.mul_comm q W]; omega]
                  rw [Nat.add_mul_div_left x q hW]
                  rw [Nat.div_eq_of_lt hxW]
                  omega
                omega
          _ = W * (q + 1) := by simp
      rw [hinner]
      rw [Nat.mul_add, ih]
      ring

private lemma op_3811_partial_sharp_elementary_upper_bound_small_delays_sum_rem
    (W q r : ℕ) (hW : 0 < W) (hr : r < W) :
    2 * (∑ j ∈ Finset.range (q * W + r), (j / W + 1)) =
      W * q * (q + 1) + 2 * r * (q + 1) := by
  rw [Finset.sum_range_add]
  have hinner : ∑ x ∈ Finset.range r, ((q * W + x) / W + 1) = r * (q + 1) := by
    calc
      ∑ x ∈ Finset.range r, ((q * W + x) / W + 1)
          = ∑ x ∈ Finset.range r, (q + 1) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxr : x < r := Finset.mem_range.mp hx
            have hxW : x < W := lt_trans hxr hr
            have hdiv : (q * W + x) / W = q := by
              rw [show q * W + x = x + W * q by rw [Nat.mul_comm q W]; omega]
              rw [Nat.add_mul_div_left x q hW]
              rw [Nat.div_eq_of_lt hxW]
              omega
            omega
      _ = r * (q + 1) := by simp
  rw [hinner, Nat.mul_add, op_3811_partial_sharp_elementary_upper_bound_small_delays_sum_blocks W q hW]
  ring

private lemma op_3811_partial_sharp_elementary_upper_bound_small_delays_sharp_capacity
    (B W n : ℕ) (hW : 1 ≤ W)
    (hB : 2 * n * W ≤ B * (B + W)) :
    n ≤ ∑ i : Fin B, ((B - 1 - i.val) / W + 1) := by
  have hWpos : 0 < W := Nat.lt_of_lt_of_le Nat.zero_lt_one hW
  rw [Fin.sum_univ_eq_sum_range (fun x => (B - 1 - x) / W + 1) B]
  rw [op_3811_partial_elementary_upper_bound_small_delays_sum_reflect_range B
    (fun x => x / W + 1)]
  set q := B / W with hq
  set r := B % W with hr
  have hrlt : r < W := Nat.mod_lt B hWpos
  have hdecomp : B = q * W + r := by
    have h := Nat.div_add_mod B W
    rw [← hq, ← hr] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  have hsum : 2 * (∑ j ∈ Finset.range B, (j / W + 1)) =
      W * q * (q + 1) + 2 * r * (q + 1) := by
    rw [hdecomp]
    exact op_3811_partial_sharp_elementary_upper_bound_small_delays_sum_rem W q r hWpos hrlt
  set S := ∑ j ∈ Finset.range B, (j / W + 1) with hS
  have hle : B * (B + W) ≤ 2 * W * S := by
    have htwos : 2 * W * S = W * (2 * S) := by ring
    rw [htwos, hsum, hdecomp]
    have hsubadd : W - r + r = W := Nat.sub_add_cancel (le_of_lt hrlt)
    nlinarith [Nat.zero_le (r * (W - r))]
  have h2 : (2 * W) * n ≤ (2 * W) * S := by
    calc (2 * W) * n = 2 * n * W := by ring
      _ ≤ B * (B + W) := hB
      _ ≤ (2 * W) * S := hle
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- Sharp elementary upper bound of Theorem 1.4(a) of arXiv:2612.24508 for small delays w_max ∈ {2, 3, 4}: bw(G) ≤ ⌈(√(8n · w_max + w_max²) - w_max) / 2⌉. -/
theorem op_3811_partial_sharp_elementary_upper_bound_small_delays
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (w_max : ℕ+) (hw_max : w_max ∈ ({2, 3, 4} : Set ℕ+))
    (w : V → ℕ+) (hw : ∀ v, w v ≤ w_max) :
    vertex_weighted_burning_number G w ≤
      Nat.ceil ((Real.sqrt (8 * (Fintype.card V : ℝ) * (w_max : ℝ) + (w_max : ℝ) ^ 2) - (w_max : ℝ)) / 2) := by
  classical
  set W : ℕ := (w_max : ℕ) with hW
  set n : ℕ := Fintype.card V with hn
  set B : ℕ := Nat.ceil ((Real.sqrt (8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2) - (W : ℝ)) / 2) with hB
  have hW1 : 1 ≤ W := by
    have := w_max.pos
    omega
  have hBineq : 2 * n * W ≤ B * (B + W) := by
    have hB_ge : (Real.sqrt (8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2) - (W : ℝ)) / 2 ≤ (B : ℝ) := by
      rw [hB]
      exact Nat.le_ceil _
    have hsqrt_le : Real.sqrt (8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2) ≤ 2 * (B : ℝ) + (W : ℝ) := by linarith
    have hnonneg : 0 ≤ 2 * (B : ℝ) + (W : ℝ) := by positivity
    have hsq : 8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2 ≤ (2 * (B : ℝ) + (W : ℝ)) ^ 2 := by
      have h := Real.sq_sqrt (show 0 ≤ 8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2 by positivity)
      nlinarith [Real.sqrt_nonneg (8 * (n : ℝ) * (W : ℝ) + (W : ℝ) ^ 2)]
    have hreal : (2 : ℝ) * (n : ℝ) * (W : ℝ) ≤ (B : ℝ) * ((B : ℝ) + (W : ℝ)) := by
      nlinarith
    exact_mod_cast hreal
  have hcap := op_3811_partial_sharp_elementary_upper_bound_small_delays_sharp_capacity B W n hW1 hBineq
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hcover : ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B,
      T.dist (x i) v ≤ (B - 1 - i.val) / W := by
    obtain ⟨x, hx⟩ := op_3811_partial_elementary_upper_bound_small_delays_cover_aux
      (V := V) hT n (Finset.univ) (by simp [hn])
      B (fun i : Fin B => (B - 1 - i.val) / W)
      (by
        intro i j hij
        have hij' : i.val ≤ j.val := hij
        exact Nat.div_le_div_right (by omega))
      (by
        have hcard : (Finset.univ : Finset V).card = n := by simp [hn]
        rw [hcard]; exact hcap)
      (by
        intro u _ v _
        obtain ⟨q⟩ := hT.connected u v
        refine ⟨q.toPath, (q.toPath).isPath, ?_⟩
        intro z _
        exact Finset.mem_univ z)
    exact ⟨x, fun v => hx v (Finset.mem_univ v)⟩
  obtain ⟨x, hx⟩ := hcover
  refine Nat.sInf_le ?_
  refine ⟨x, ?_⟩
  intro v
  obtain ⟨i, hi⟩ := hx v
  refine ⟨i, ?_⟩
  have hdw : directed_weighted_dist G w (x i) v ≤ ((W * G.dist (x i) v : ℕ) : ℕ∞) :=
    op_3811_partial_elementary_upper_bound_small_delays_dw_le G hG w W
      (fun u => by have := hw u; exact_mod_cast this) (x i) v
  have hTGd : G.dist (x i) v ≤ T.dist (x i) v := (hT.connected (x i) v).dist_anti hTG
  have hmul : W * G.dist (x i) v ≤ B - 1 - i.val := by
    have h1 : W * G.dist (x i) v ≤ W * (T.dist (x i) v) := Nat.mul_le_mul_left W hTGd
    have h2 : W * (T.dist (x i) v) ≤ W * ((B - 1 - i.val) / W) := Nat.mul_le_mul_left W hi
    have h3 : W * ((B - 1 - i.val) / W) ≤ B - 1 - i.val := Nat.mul_div_le (B - 1 - i.val) W
    omega
  calc directed_weighted_dist G w (x i) v ≤ ((W * G.dist (x i) v : ℕ) : ℕ∞) := hdw
    _ ≤ ((B - 1 - i.val : ℕ) : ℕ∞) := by exact_mod_cast hmul
    _ = (B : ℕ∞) - 1 - (i.val : ℕ∞) :=
      op_3811_partial_elementary_upper_bound_small_delays_cast_fin_eq B i

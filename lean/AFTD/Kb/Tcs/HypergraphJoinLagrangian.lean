import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphLagrangian
import AFTD.Kb.Tcs.HypergraphJoin
import AFTD.Kb.Tcs.HypergraphWeightJoin
import AFTD.Kb.Tcs.HypergraphWeightSmul
import AFTD.Kb.Tcs.PowMulOneSubPowLe
import AFTD.Kb.Tcs.HypergraphWeight

/-!
# hypergraph_join_lagrangian

Topic: combinatorics   Node: 31fcea44375b

Provenance: formalization of a published result. Source: arXiv:2612.05804 Lemma 7 -- A note on hypergraph non-jumps

Let V and W be finite types with decidable equality, and let r, s ≥ 1 be natural numbers. For any r-uniform hypergraph G : Finset (Finset V) (satisfying ∀ e ∈ G, e.card = r) and s-uniform hypergraph H : Finset (Finset W) (satisfying ∀ f ∈ H, f.card = s), the Lagrangian of their join hypergraph_join G H on V ⊕ W equals (r^r * s^s / (r + s)^(r + s)) * hypergraph_lagrangian G * hypergraph_lagrangian H.
-/

lemma hypergraph_join_lagrangian_weight_nonneg {V : Type*} (G : Finset (Finset V)) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) : 0 ≤ hypergraph_weight G w := by
  dsimp [hypergraph_weight]
  apply Finset.sum_nonneg
  intro e _
  apply Finset.prod_nonneg
  intro v _
  exact hw v

lemma hypergraph_join_lagrangian_weight_le_card {V : Type*} [Fintype V] (G : Finset (Finset V)) (w : V → ℝ)
    (hw : w ∈ stdSimplex ℝ V) : hypergraph_weight G w ≤ G.card := by
  obtain ⟨hw0, hw1⟩ := hw
  have hw_le_one : ∀ v, w v ≤ 1 := by
    intro v
    have : w v ≤ ∑ u, w u := Finset.single_le_sum (fun u _ => hw0 u) (Finset.mem_univ v)
    rw [hw1] at this
    exact this
  dsimp [hypergraph_weight]
  have : ∑ e ∈ G, ∏ v ∈ e, w v ≤ ∑ e ∈ G, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro e _
    have h1 : ∏ v ∈ e, w v ≤ ∏ v ∈ e, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · intro v _; exact hw0 v
      · intro v _; exact hw_le_one v
    simp only [Finset.prod_const_one] at h1
    exact h1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

lemma hypergraph_join_lagrangian_bddAbove {V : Type*} [Fintype V] (G : Finset (Finset V)) :
    BddAbove {x | ∃ w ∈ stdSimplex ℝ V, ∑ e ∈ G, ∏ v ∈ e, w v = x} := by
  use G.card
  rintro x ⟨w, hw, rfl⟩
  exact hypergraph_join_lagrangian_weight_le_card G w hw

lemma hypergraph_join_lagrangian_nonneg {V : Type*} [Fintype V] (G : Finset (Finset V)) :
    0 ≤ hypergraph_lagrangian G := by
  dsimp [hypergraph_lagrangian]
  by_cases h : (stdSimplex ℝ V).Nonempty
  · obtain ⟨w, hw⟩ := h
    have h_nonneg : 0 ≤ hypergraph_weight G w := hypergraph_join_lagrangian_weight_nonneg G w hw.1
    exact le_trans h_nonneg (le_csSup (hypergraph_join_lagrangian_bddAbove G) ⟨w, hw, rfl⟩)
  · have he : {x | ∃ w ∈ stdSimplex ℝ V, (∑ e ∈ G, ∏ v ∈ e, w v) = x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, _⟩
      exact h ⟨w, hw⟩
    rw [he, Real.sSup_empty]

lemma hypergraph_join_lagrangian_weight_zero {V : Type*} (r : ℕ) (hr : 1 ≤ r) (G : Finset (Finset V))
    (hG : ∀ e ∈ G, e.card = r) : hypergraph_weight G (fun _ => 0) = 0 := by
  have h := hypergraph_weight_smul r G hG 0 (fun _ => 0)
  simp only [mul_zero] at h
  rw [h]
  have : (0 : ℝ) ^ r = 0 := zero_pow (by omega)
  rw [this, zero_mul]

lemma hypergraph_join_lagrangian_weight_zero_of_sum_zero {V : Type*} [Fintype V] (r : ℕ) (hr : 1 ≤ r)
    (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = r) (w : V → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hw_sum : ∑ v, w v = 0) :
    hypergraph_weight G w = 0 := by
  have hw_all : ∀ v, w v = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw0 i)).mp hw_sum
    intro v
    exact h v (Finset.mem_univ v)
  have hw_fun : w = fun _ => 0 := funext hw_all
  rw [hw_fun]
  exact hypergraph_join_lagrangian_weight_zero r hr G hG

lemma hypergraph_join_lagrangian_weight_scaled_le {V : Type*} [Fintype V]
    (r : ℕ) (hr : 1 ≤ r) (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = r)
    (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v) (a : ℝ) (ha : 0 ≤ a) (hw_sum : ∑ v, w v = a) :
    hypergraph_weight G w ≤ a ^ r * hypergraph_lagrangian G := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [hypergraph_join_lagrangian_weight_zero_of_sum_zero r hr G hG w hw0 hw_sum]
    have : (0 : ℝ) ^ r = 0 := zero_pow (by omega)
    rw [this, zero_mul]
  · let w' : V → ℝ := fun v => a⁻¹ * w v
    have hw'_simplex : w' ∈ stdSimplex ℝ V := by
      refine ⟨?_, ?_⟩
      · intro v
        dsimp [w']
        exact mul_nonneg (inv_nonneg.mpr ha_pos.le) (hw0 v)
      · dsimp [w']
        rw [← Finset.mul_sum, hw_sum, inv_mul_cancel₀ ha_pos.ne']
    have hw_eq : w = fun v => a * w' v := by
      ext v
      dsimp [w']
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
    rw [hw_eq, hypergraph_weight_smul r G hG a w']
    have h_le : hypergraph_weight G w' ≤ hypergraph_lagrangian G := by
      dsimp [hypergraph_lagrangian]
      exact le_csSup (hypergraph_join_lagrangian_bddAbove G) ⟨w', hw'_simplex, rfl⟩
    exact mul_le_mul_of_nonneg_left h_le (pow_nonneg ha_pos.le r)

lemma hypergraph_join_lagrangian_real_sSup_le {s : Set ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, x ≤ a) :
    sSup s ≤ a := by
  by_cases hs : s.Nonempty
  · exact csSup_le hs h
  · have : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [this, Real.sSup_empty]
    exact ha

lemma hypergraph_join_lagrangian_const_pow (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    let R : ℝ := r
    let S : ℝ := s
    let a : ℝ := R / (R + S)
    a ^ r * (1 - a) ^ s = R ^ r * S ^ s / ((r + s : ℝ) ^ (r + s)) := by
  intro R S a
  have hr0 : 0 < R := Nat.cast_pos.mpr hr
  have hs0 : 0 < S := Nat.cast_pos.mpr hs
  have hRS0 : 0 < R + S := add_pos hr0 hs0
  have ha1 : 1 - a = S / (R + S) := by
    dsimp [a]
    have : (1 : ℝ) = (R + S) / (R + S) := (div_self hRS0.ne').symm
    rw [this, ← sub_div]
    ring
  have ha_pow : a ^ r = R ^ r / (R + S) ^ r := by
    dsimp [a]
    exact div_pow R (R + S) r
  have h1a_pow : (1 - a) ^ s = S ^ s / (R + S) ^ s := by
    rw [ha1]
    exact div_pow S (R + S) s
  have h_add : (R + S) ^ (r + s) = (R + S) ^ r * (R + S) ^ s := pow_add (R + S) r s
  have h_cast : (r + s : ℝ) = R + S := by rfl
  rw [ha_pow, h1a_pow, h_cast, h_add]
  ring

lemma hypergraph_join_lagrangian_weights_simplex {V W : Type*} [Fintype V] [Fintype W]
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (w1 : V → ℝ) (hw1 : w1 ∈ stdSimplex ℝ V)
    (w2 : W → ℝ) (hw2 : w2 ∈ stdSimplex ℝ W) :
    Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w') ∈ stdSimplex ℝ (V ⊕ W) := by
  obtain ⟨hw1_0, hw1_1⟩ := hw1
  obtain ⟨hw2_0, hw2_1⟩ := hw2
  refine ⟨?_, ?_⟩
  · intro x
    cases x with
    | inl v =>
      dsimp [Sum.elim]
      exact mul_nonneg ha0 (hw1_0 v)
    | inr w' =>
      dsimp [Sum.elim]
      exact mul_nonneg (by linarith) (hw2_0 w')
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hw1_1, hw2_1, mul_one, mul_one]
    linarith

lemma hypergraph_join_lagrangian_mul_sSup_le {s : Set ℝ} (c L : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (h : ∀ x ∈ s, c * x ≤ L) : c * sSup s ≤ L := by
  by_cases hs : s.Nonempty
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [zero_mul]
      obtain ⟨x, hx⟩ := hs
      have := h x hx
      simp only [zero_mul] at this
      exact this
    · have h_le : ∀ x ∈ s, x ≤ L / c := by
        intro x hx
        rw [le_div_iff₀' hc_pos]
        exact h x hx
      have hsSup : sSup s ≤ L / c := csSup_le hs h_le
      rwa [le_div_iff₀' hc_pos] at hsSup
  · have : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [this, Real.sSup_empty, mul_zero]
    exact hL

lemma hypergraph_join_lagrangian_double_mul_sSup_le {S_G S_H : Set ℝ} (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h_nonneg_H : ∀ y ∈ S_H, 0 ≤ y) (hsSup_G_nonneg : 0 ≤ sSup S_G)
    (h : ∀ x ∈ S_G, ∀ y ∈ S_H, C * x * y ≤ L) :
    C * sSup S_G * sSup S_H ≤ L := by
  have step1 : ∀ y ∈ S_H, (C * sSup S_G) * y ≤ L := by
    intro y hy
    have hc : 0 ≤ C * y := mul_nonneg hC (h_nonneg_H y hy)
    have h1 : ∀ x ∈ S_G, (C * y) * x ≤ L := by
      intro x hx
      have := h x hx y hy
      ring_nf at this ⊢
      exact this
    have h2 := hypergraph_join_lagrangian_mul_sSup_le (C * y) L hc hL h1
    ring_nf at h2 ⊢
    exact h2
  have hc2 : 0 ≤ C * sSup S_G := mul_nonneg hC hsSup_G_nonneg
  have h3 := hypergraph_join_lagrangian_mul_sSup_le (C * sSup S_G) L hc2 hL step1
  exact h3

/-- Lagrangian multiplicativity of the hypergraph join. -/
theorem hypergraph_join_lagrangian {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (G : Finset (Finset V)) (H : Finset (Finset W)) (hG : ∀ e ∈ G, e.card = r) (hH : ∀ f ∈ H, f.card = s) : hypergraph_lagrangian (hypergraph_join G H) = ((r : ℝ) ^ r * (s : ℝ) ^ s / ((r + s : ℝ) ^ (r + s))) * hypergraph_lagrangian G * hypergraph_lagrangian H := by
  set C : ℝ := (r : ℝ) ^ r * (s : ℝ) ^ s / ((r + s : ℝ) ^ (r + s))
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h_add0 : (0 : ℝ) < (r + s : ℝ) := add_pos hr0 hs0
  have hC0 : 0 ≤ C :=
    div_nonneg (mul_nonneg (pow_nonneg hr0.le r) (pow_nonneg hs0.le s)) (pow_nonneg h_add0.le (r + s))
  apply le_antisymm
  · have h_lag_nonneg : 0 ≤ C * hypergraph_lagrangian G * hypergraph_lagrangian H :=
      mul_nonneg (mul_nonneg hC0 (hypergraph_join_lagrangian_nonneg G)) (hypergraph_join_lagrangian_nonneg H)
    dsimp [hypergraph_lagrangian]
    apply hypergraph_join_lagrangian_real_sSup_le h_lag_nonneg
    rintro x ⟨w, hw, rfl⟩
    change hypergraph_weight (hypergraph_join G H) w ≤ _
    rw [hypergraph_weight_join G H w]
    set a : ℝ := ∑ v, w (Sum.inl v)
    have ha0 : 0 ≤ a := Finset.sum_nonneg (fun v _ => hw.1 (Sum.inl v))
    have h_sum := hw.2
    have h_split : (∑ x, w x) = a + ∑ w', w (Sum.inr w') := by
      rw [Fintype.sum_sum_type]
    have h_inr_sum : ∑ w', w (Sum.inr w') = 1 - a := by
      linarith [h_sum, h_split]
    have h1a0 : 0 ≤ 1 - a := by
      rw [← h_inr_sum]
      exact Finset.sum_nonneg (fun w' _ => hw.1 (Sum.inr w'))
    have ha1 : a ≤ 1 := by linarith
    have hw_inl_nonneg : ∀ v, 0 ≤ (w ∘ Sum.inl) v := fun v => hw.1 (Sum.inl v)
    have hw_inr_nonneg : ∀ w', 0 ≤ (w ∘ Sum.inr) w' := fun w' => hw.1 (Sum.inr w')
    have hG_le := hypergraph_join_lagrangian_weight_scaled_le r hr G hG (w ∘ Sum.inl) hw_inl_nonneg a ha0 rfl
    have hH_le := hypergraph_join_lagrangian_weight_scaled_le s hs H hH (w ∘ Sum.inr) hw_inr_nonneg (1 - a) h1a0 h_inr_sum
    have hH_nonneg : 0 ≤ hypergraph_weight H (w ∘ Sum.inr) := hypergraph_join_lagrangian_weight_nonneg H _ hw_inr_nonneg
    have h_prod_le := mul_le_mul hG_le hH_le hH_nonneg (by
      have : 0 ≤ hypergraph_lagrangian G := hypergraph_join_lagrangian_nonneg G
      exact mul_nonneg (pow_nonneg ha0 r) this)
    have h_pow_le : a ^ r * (1 - a) ^ s ≤ C := pow_mul_one_sub_pow_le r s hr hs a ha0 ha1
    have h_prod_lag_nonneg : 0 ≤ hypergraph_lagrangian G * hypergraph_lagrangian H :=
      mul_nonneg (hypergraph_join_lagrangian_nonneg G) (hypergraph_join_lagrangian_nonneg H)
    have h_scale := mul_le_mul_of_nonneg_right h_pow_le h_prod_lag_nonneg
    calc hypergraph_weight G (w ∘ Sum.inl) * hypergraph_weight H (w ∘ Sum.inr)
      _ ≤ (a ^ r * hypergraph_lagrangian G) * ((1 - a) ^ s * hypergraph_lagrangian H) := h_prod_le
      _ = (a ^ r * (1 - a) ^ s) * (hypergraph_lagrangian G * hypergraph_lagrangian H) := by ring
      _ ≤ C * (hypergraph_lagrangian G * hypergraph_lagrangian H) := h_scale
      _ = C * hypergraph_lagrangian G * hypergraph_lagrangian H := by ring
  · set L : ℝ := hypergraph_lagrangian (hypergraph_join G H)
    have hL : 0 ≤ L := hypergraph_join_lagrangian_nonneg (hypergraph_join G H)
    have h_nonneg_H : ∀ y ∈ {x | ∃ w ∈ stdSimplex ℝ W, ∑ e ∈ H, ∏ v ∈ e, w v = x}, 0 ≤ y := by
      rintro y ⟨w2, hw2, rfl⟩
      exact hypergraph_join_lagrangian_weight_nonneg H w2 hw2.1
    have hsSup_G_nonneg : 0 ≤ hypergraph_lagrangian G := hypergraph_join_lagrangian_nonneg G
    have h_pairs : ∀ x ∈ {x | ∃ w ∈ stdSimplex ℝ V, ∑ e ∈ G, ∏ v ∈ e, w v = x},
        ∀ y ∈ {x | ∃ w ∈ stdSimplex ℝ W, ∑ e ∈ H, ∏ v ∈ e, w v = x}, C * x * y ≤ L := by
      rintro x ⟨w1, hw1, rfl⟩ y ⟨w2, hw2, rfl⟩
      set a : ℝ := (r : ℝ) / ((r : ℝ) + (s : ℝ))
      have ha0 : 0 ≤ a := div_nonneg hr0.le h_add0.le
      have ha1 : a ≤ 1 := by
        rw [div_le_iff₀ h_add0]
        linarith
      have hw_join : Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w') ∈ stdSimplex ℝ (V ⊕ W) :=
        hypergraph_join_lagrangian_weights_simplex a ha0 ha1 w1 hw1 w2 hw2
      have h_weight_join_le : hypergraph_weight (hypergraph_join G H)
          (Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w')) ≤ L := by
        dsimp [L, hypergraph_lagrangian]
        exact le_csSup (hypergraph_join_lagrangian_bddAbove (hypergraph_join G H)) ⟨_, hw_join, rfl⟩
      have h_decomp : hypergraph_weight (hypergraph_join G H)
          (Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w')) =
          C * hypergraph_weight G w1 * hypergraph_weight H w2 := by
        rw [hypergraph_weight_join]
        have h_inl : (Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w')) ∘ Sum.inl = fun v => a * w1 v := by
          ext v; rfl
        have h_inr : (Sum.elim (fun v => a * w1 v) (fun w' => (1 - a) * w2 w')) ∘ Sum.inr = fun w' => (1 - a) * w2 w' := by
          ext w'; rfl
        rw [h_inl, h_inr, hypergraph_weight_smul r G hG a w1, hypergraph_weight_smul s H hH (1 - a) w2]
        have h_const := hypergraph_join_lagrangian_const_pow r s hr hs
        calc (a ^ r * hypergraph_weight G w1) * ((1 - a) ^ s * hypergraph_weight H w2)
          _ = (a ^ r * (1 - a) ^ s) * hypergraph_weight G w1 * hypergraph_weight H w2 := by ring
          _ = C * hypergraph_weight G w1 * hypergraph_weight H w2 := by rw [h_const]
      rw [h_decomp] at h_weight_join_le
      exact h_weight_join_le
    change C * sSup {x | ∃ w ∈ stdSimplex ℝ V, ∑ e ∈ G, ∏ v ∈ e, w v = x} *
        sSup {x | ∃ w ∈ stdSimplex ℝ W, ∑ e ∈ H, ∏ v ∈ e, w v = x} ≤ L
    exact hypergraph_join_lagrangian_double_mul_sSup_le C L hC0 hL h_nonneg_H hsSup_G_nonneg h_pairs

import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.GraphCorona
import AFTD.Kb.Tcs.CompleteGraphMinusEdge
import AFTD.Kb.Tcs.PolyIsLogConcave
import AFTD.Kb.Tcs.C

/-!
# op_3930_k1_corona_log_concave

Topic: combinatorics   Node: d7c3de6248c2

Provenance: original. Related work: arXiv:2612.26438 after Thm 1.1

For every integer p ≥ 2, the independence polynomial of the corona graph K_1 ∘ (K_p - e) is log-concave.
-/

private lemma op_3930_k1_corona_log_concave_not_adj_minus_edge (p : ℕ) (hp : 2 ≤ p) {u v : Fin p} (huv : u ≠ v)
    (h : ¬ (complete_graph_minus_edge p hp).Adj u v) :
    (u = ⟨0, by omega⟩ ∧ v = ⟨1, by omega⟩) ∨
    (u = ⟨1, by omega⟩ ∧ v = ⟨0, by omega⟩) := by
  by_contra hE
  apply h
  refine ⟨huv, ?_⟩
  simpa using hE

private lemma op_3930_k1_corona_log_concave_indepSet_card_le_two (p : ℕ) (hp : 2 ≤ p)
    (s : Finset (Fin 1 ⊕ Fin 1 × Fin p))
    (hs : (graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp)).IsIndepSet
      (s : Set (Fin 1 ⊕ Fin 1 × Fin p))) :
    s.card ≤ 2 := by
  classical
  let G : SimpleGraph (Fin 1 ⊕ Fin 1 × Fin p) :=
    graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp)
  let root : Fin 1 ⊕ Fin 1 × Fin p := Sum.inl (0 : Fin 1)
  by_cases hroot : root ∈ s
  · have hsub : s ⊆ {root} := by
      intro x hx
      rw [Finset.mem_singleton]
      cases x with
      | inl u =>
          congr
          exact Subsingleton.elim u 0
      | inr y =>
          exfalso
          have hrootmem : root ∈ (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := by exact hroot
          have hxmem : Sum.inr y ∈ (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := by exact hx
          have hneq : root ≠ Sum.inr y := by simp [root]
          have hy : y.1 = (0 : Fin 1) := Subsingleton.elim y.1 0
          have hadj : G.Adj root (Sum.inr y) := by
            simp [G, root, graph_corona, hy]
          exact hs hrootmem hxmem hneq hadj
    calc
      s.card ≤ ({root} : Finset (Fin 1 ⊕ Fin 1 × Fin p)).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ ≤ 2 := by omega
  · by_contra hle
    have h2 : 2 < s.card := by omega
    rw [Finset.two_lt_card_iff] at h2
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h2
    have leaf : ∀ {x : Fin 1 ⊕ Fin 1 × Fin p}, x ∈ s →
        ∃ w : Fin p, x = Sum.inr ((0 : Fin 1), w) := by
      intro x hx
      cases x with
      | inl u =>
          exfalso
          apply hroot
          have hu : u = (0 : Fin 1) := Subsingleton.elim u 0
          simpa [root, hu] using hx
      | inr y =>
          refine ⟨y.2, ?_⟩
          congr 1
          exact Prod.ext (Subsingleton.elim y.1 0) rfl
    obtain ⟨w1, rfl⟩ := leaf ha
    obtain ⟨w2, hb_eq⟩ := leaf hb
    obtain ⟨w3, hc_eq⟩ := leaf hc
    subst b
    subst c
    have hw12 : w1 ≠ w2 := by
      intro hw
      apply hab
      simp [hw]
    have hw13 : w1 ≠ w3 := by
      intro hw
      apply hac
      simp [hw]
    have hw23 : w2 ≠ w3 := by
      intro hw
      apply hbc
      simp [hw]
    have hs' : G.IsIndepSet (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := hs
    have mem1 : Sum.inr ((0 : Fin 1), w1) ∈ (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := by
      simpa using ha
    have mem2 : Sum.inr ((0 : Fin 1), w2) ∈ (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := by
      simpa using hb
    have mem3 : Sum.inr ((0 : Fin 1), w3) ∈ (s : Set (Fin 1 ⊕ Fin 1 × Fin p)) := by
      simpa using hc
    have neq12' : (Sum.inr ((0 : Fin 1), w1) : Fin 1 ⊕ Fin 1 × Fin p) ≠
        Sum.inr ((0 : Fin 1), w2) := by
      simpa using hab
    have neq13' : (Sum.inr ((0 : Fin 1), w1) : Fin 1 ⊕ Fin 1 × Fin p) ≠
        Sum.inr ((0 : Fin 1), w3) := by
      simpa using hac
    have hAdjG : ∀ {u v : Fin p}, (complete_graph_minus_edge p hp).Adj u v →
        G.Adj (Sum.inr ((0 : Fin 1), u)) (Sum.inr ((0 : Fin 1), v)) := by
      intro u v huv
      simp [G, graph_corona, huv]
    by_cases h12 : (complete_graph_minus_edge p hp).Adj w1 w2
    · exact hs' mem1 mem2 neq12' (hAdjG h12)
    · have e12 := op_3930_k1_corona_log_concave_not_adj_minus_edge p hp hw12 h12
      by_cases h13 : (complete_graph_minus_edge p hp).Adj w1 w3
      · exact hs' mem1 mem3 neq13' (hAdjG h13)
      · have e13 := op_3930_k1_corona_log_concave_not_adj_minus_edge p hp hw13 h13
        rcases e12 with ⟨h10, h21⟩ | ⟨h11, h20⟩
        · rcases e13 with ⟨_, h31⟩ | ⟨_, h30⟩
          · exact hw23 (h21.trans h31.symm)
          · exact hw13 (h10.trans h30.symm)
        · rcases e13 with ⟨_, h31⟩ | ⟨_, h30⟩
          · exact hw13 (h11.trans h31.symm)
          · exact hw23 (h20.trans h30.symm)

private lemma op_3930_k1_corona_log_concave_indep_pair_eq (p : ℕ) (hp : 2 ≤ p)
    (s : Finset (Fin 1 ⊕ Fin 1 × Fin p))
    (hs : (graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp)).IsNIndepSet 2 s) :
    s = {Sum.inr ((0 : Fin 1), (⟨0, by omega⟩ : Fin p)),
         Sum.inr ((0 : Fin 1), (⟨1, by omega⟩ : Fin p))} := by
  classical
  let G : SimpleGraph (Fin 1 ⊕ Fin 1 × Fin p) :=
    graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp)
  have hcard : s.card = 2 := hs.card_eq
  rw [Finset.card_eq_two] at hcard
  obtain ⟨x, y, hxy, rfl⟩ := hcard
  have hs' : G.IsIndepSet (({x, y} : Finset (Fin 1 ⊕ Fin 1 × Fin p)) :
      Set (Fin 1 ⊕ Fin 1 × Fin p)) := hs.isIndepSet
  have leaf_x : ∃ a : Fin p, x = Sum.inr ((0 : Fin 1), a) := by
    cases x with
    | inl u =>
        exfalso
        cases y with
        | inl v =>
            have huv : u = v := Subsingleton.elim u v
            apply hxy
            simp [huv]
        | inr z =>
            have hz : z.1 = u := Subsingleton.elim z.1 u
            have hadj : G.Adj (Sum.inl u) (Sum.inr z) := by
              simp [G, graph_corona, hz]
            exact hs' (by simp) (by simp) hxy hadj
    | inr z =>
        refine ⟨z.2, ?_⟩
        congr 1
        exact Prod.ext (Subsingleton.elim z.1 0) rfl
  have leaf_y : ∃ b : Fin p, y = Sum.inr ((0 : Fin 1), b) := by
    cases y with
    | inl v =>
        exfalso
        cases x with
        | inl u =>
            have huv : u = v := Subsingleton.elim u v
            apply hxy
            simp [huv]
        | inr z =>
            have hz : z.1 = v := Subsingleton.elim z.1 v
            have hadj : G.Adj (Sum.inl v) (Sum.inr z) := by
              simp [G, graph_corona, hz]
            exact hs' (by simp) (by simp) hxy.symm hadj
    | inr z =>
        refine ⟨z.2, ?_⟩
        congr 1
        exact Prod.ext (Subsingleton.elim z.1 0) rfl
  obtain ⟨a, rfl⟩ := leaf_x
  obtain ⟨b, rfl⟩ := leaf_y
  have hab : a ≠ b := by
    intro h
    apply hxy
    simp [h]
  have hnotAdj : ¬ (complete_graph_minus_edge p hp).Adj a b := by
    intro hAdj
    have hadj : G.Adj (Sum.inr ((0 : Fin 1), a)) (Sum.inr ((0 : Fin 1), b)) := by
      simp [G, graph_corona, hAdj]
    exact hs' (by simp) (by simp) hxy hadj
  have hE := op_3930_k1_corona_log_concave_not_adj_minus_edge p hp hab hnotAdj
  rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst a
    subst b
    rfl
  · subst a
    subst b
    rw [Finset.pair_comm]

private theorem op_3930_k1_corona_log_concave_coeff_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    (graph_indep_poly G).coeff k = ((G.indepSetFinset k).card : ℝ) := by
  classical
  rw [graph_indep_poly]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    simp [Ne.symm hbk]
  · intro hknot
    exfalso
    exact hknot (by simp only [Finset.mem_range]; omega)

private theorem op_3930_k1_corona_log_concave_coeff_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : Fintype.card V < k) :
    (graph_indep_poly G).coeff k = 0 := by
  classical
  rw [graph_indep_poly]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro b hb
  simp only [Finset.mem_range] at hb
  have hbk : ¬ (k = b) := by omega
  simp [hbk]

private theorem op_3930_k1_corona_log_concave_coeff_zero (p : ℕ) (hp : 2 ≤ p)
    [DecidableRel (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).Adj] :
    (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp))).coeff 0 = 1 := by
  have hk : 0 ≤ Fintype.card (Fin 1 ⊕ Fin 1 × Fin p) := by omega
  rw [op_3930_k1_corona_log_concave_coeff_eq_card _ 0 hk]
  have h : (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).indepSetFinset 0 = {∅} := by
    ext s
    simp only [SimpleGraph.mem_indepSetFinset_iff, Finset.mem_singleton]
    constructor
    · intro hs
      exact Finset.card_eq_zero.mp hs.card_eq
    · intro hs
      subst hs
      exact ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩
  rw [h]
  simp

private theorem op_3930_k1_corona_log_concave_coeff_one_ge_one (p : ℕ) (hp : 2 ≤ p)
    [DecidableRel (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).Adj] :
    (1 : ℝ) ≤ (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp))).coeff 1 := by
  have hk : 1 ≤ Fintype.card (Fin 1 ⊕ Fin 1 × Fin p) := by simp
  rw [op_3930_k1_corona_log_concave_coeff_eq_card _ 1 hk]
  have hmem : ({Sum.inl (0 : Fin 1)} : Finset (Fin 1 ⊕ Fin 1 × Fin p)) ∈
      (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp)).indepSetFinset 1 := by
    rw [SimpleGraph.mem_indepSetFinset_iff]
    refine ⟨?_, by simp⟩
    simp [SimpleGraph.IsIndepSet]
  have hpos : 0 < ((graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp)).indepSetFinset 1).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  have hgeNat : 1 ≤ ((graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp)).indepSetFinset 1).card := by omega
  exact_mod_cast hgeNat

private theorem op_3930_k1_corona_log_concave_coeff_two_le_one (p : ℕ) (hp : 2 ≤ p)
    [DecidableRel (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).Adj] :
    (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp))).coeff 2 ≤ 1 := by
  have hcard : Fintype.card (Fin 1 ⊕ Fin 1 × Fin p) = 1 + p := by simp
  have hk : 2 ≤ Fintype.card (Fin 1 ⊕ Fin 1 × Fin p) := by omega
  rw [op_3930_k1_corona_log_concave_coeff_eq_card _ 2 hk]
  let pair : Finset (Fin 1 ⊕ Fin 1 × Fin p) :=
    {Sum.inr ((0 : Fin 1), (⟨0, by omega⟩ : Fin p)),
     Sum.inr ((0 : Fin 1), (⟨1, by omega⟩ : Fin p))}
  have hsubset : (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).indepSetFinset 2 ⊆ {pair} := by
    intro s hs
    rw [Finset.mem_singleton]
    rw [SimpleGraph.mem_indepSetFinset_iff] at hs
    exact op_3930_k1_corona_log_concave_indep_pair_eq p hp s hs
  have hle := Finset.card_le_card hsubset
  have hleNat : ((graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).indepSetFinset 2).card ≤ 1 := by
    simpa [pair] using hle
  exact_mod_cast hleNat

private theorem op_3930_k1_corona_log_concave_coeff_ge_three (p : ℕ) (hp : 2 ≤ p)
    [DecidableRel (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp)).Adj]
    (m : ℕ) (hm : 3 ≤ m) :
    (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
      (complete_graph_minus_edge p hp))).coeff m = 0 := by
  by_cases hle : m ≤ Fintype.card (Fin 1 ⊕ Fin 1 × Fin p)
  · rw [op_3930_k1_corona_log_concave_coeff_eq_card _ m hle]
    have hempty : (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp)).indepSetFinset m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [SimpleGraph.mem_indepSetFinset_iff] at hs
      have hle2 := op_3930_k1_corona_log_concave_indepSet_card_le_two p hp s hs.isIndepSet
      have hcard := hs.card_eq
      omega
    simp [hempty]
  · have hlt : Fintype.card (Fin 1 ⊕ Fin 1 × Fin p) < m := by omega
    exact op_3930_k1_corona_log_concave_coeff_eq_zero _ m hlt

/-- For any p ≥ 2, the corona of a single-vertex graph with K_p - e has a log-concave independence polynomial. -/
theorem op_3930_k1_corona_log_concave (p : ℕ) (hp : 2 ≤ p) :
    letI : DecidableRel (graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp)).Adj := Classical.decRel _
    poly_is_log_concave (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1)) (complete_graph_minus_edge p hp))) := by
  classical
  unfold poly_is_log_concave
  intro k hk
  by_cases hk1 : k = 1
  · subst k
    change (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp))).coeff 0 *
      (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp))).coeff 2 ≤
      (graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp))).coeff 1 ^ 2
    have h0 := op_3930_k1_corona_log_concave_coeff_zero p hp
    have h2le := op_3930_k1_corona_log_concave_coeff_two_le_one p hp
    have h1ge := op_3930_k1_corona_log_concave_coeff_one_ge_one p hp
    have h1sq : (1 : ℝ) ≤ ((graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp))).coeff 1) ^ 2 := by
      nlinarith [sq_nonneg (((graph_indep_poly (graph_corona (⊤ : SimpleGraph (Fin 1))
        (complete_graph_minus_edge p hp))).coeff 1) - 1)]
    rw [h0]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hzero := op_3930_k1_corona_log_concave_coeff_ge_three p hp (k + 1) (by omega)
    rw [hzero, mul_zero]
    exact sq_nonneg _

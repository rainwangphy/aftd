import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130PathQuadraticWitness
import AFTD.Kb.Tcs.CarpoolGreedyTailProbability
import AFTD.Kb.Tcs.CarpoolGreedyTailCount
import AFTD.Kb.Tcs.CarpoolMaxDiscrepancy
import AFTD.Kb.Tcs.CarpoolGreedyOrientations

/-!
# not_op_2130_repeated_path_greedy_sharp_cubic_exponential_tail

Topic: online_algorithms   Node: 5985048fc86e

Provenance: original. Related work: OP-2130, nested path schedules with repeated requests. Related work arXiv:2609.21348, Theorem 1.1 (deterministic greedy bound) and arXiv:2611.00388, Theorem 1.2 (a different randomized algorithm).

The following conjunction is false. (1) There exist positive real c and C such that for every natural n, every list of T edges on the n-vertex path with repetitions allowed, and every natural D ≥ 1, the fraction of the 2^T Boolean tie-coin tapes for which greedy carpooling reaches absolute discrepancy at least D at any vertex and prefix is at most C T exp(−c D³). (2) There exists a positive real C′ such that for every natural D ≥ 1 there is a list of at most D³ edges on the path with 2D vertices for which the same fraction is at least exp(−C′ D³).
-/

set_option maxHeartbeats 500000 in
theorem op2130_no_cubic_of_quadratic
    (hquad : ∀ D : ℕ, 1 ≤ D →
      ∃ (n : ℕ) (es : List (Fin n × Fin n)),
        (∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2) ∧
        es.length ≤ 2 ^ (100 * (D + 1)^2) ∧
        1 ≤ (2 : ℝ) ^ (100 * (D + 1)^2) * carpool_greedy_tail_probability n es D) :
    ¬ ((∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (edges : List (Fin n × Fin n))
        (_hpath : ∀ e ∈ edges, (SimpleGraph.pathGraph n).Adj e.1 e.2)
        (D : ℕ) (_hD : 1 ≤ D),
        let T := edges.length
        let high_discrepancy := Finset.univ.filter (fun r : Fin T → Bool =>
          D ≤ carpool_max_discrepancy n edges
            (carpool_greedy_orientations n edges (List.ofFn r)))
        ((high_discrepancy.card : ℝ) / (2 ^ T : ℝ)) ≤
          C * (T : ℝ) * Real.exp (-c * (D : ℝ) ^ 3)) ∧
    (∃ (C' : ℝ), 0 < C' ∧
      ∀ (D : ℕ) (_hD : 1 ≤ D),
        ∃ (edges : List (Fin (2 * D) × Fin (2 * D))),
          (∀ e ∈ edges, (SimpleGraph.pathGraph (2 * D)).Adj e.1 e.2) ∧
          edges.length ≤ D ^ 3 ∧
          let T := edges.length
          let high_discrepancy := Finset.univ.filter (fun r : Fin T → Bool =>
            D ≤ carpool_max_discrepancy (2 * D) edges
              (carpool_greedy_orientations (2 * D) edges (List.ofFn r)))
          Real.exp (-C' * (D : ℝ) ^ 3) ≤ ((high_discrepancy.card : ℝ) / (2 ^ T : ℝ)))) := by
  rintro ⟨⟨c, C, hc, hC, hupper⟩, _⟩
  obtain ⟨D, hD⟩ := exists_nat_gt (max 1 ((C + 800) / c))
  have hD1 : (1 : ℝ) < D := lt_of_le_of_lt (le_max_left _ _) hD
  have hDn : 1 ≤ D := by exact_mod_cast hD1.le
  have hbig : C + 800 < (D : ℝ) * c :=
    (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hD)
  let N : ℕ := 100 * (D + 1) ^ 2
  have hN : (N : ℝ) ≤ 400 * (D : ℝ) ^ 2 := by
    dsimp only [N]
    push_cast
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)
      (show (D : ℝ) + 1 ≤ 2 * D by linarith only [hD1]) 2
    linarith only [hsq]
  have hcube : (N : ℝ) + (C + N + -c * (D : ℝ)^3) < 0 := by
    have hs : (1 : ℝ) ≤ (D : ℝ)^2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD1.le 2
    have hpos : 0 < (D : ℝ)^2 := by linarith only [hs]
    have hmul := mul_lt_mul_of_pos_right hbig hpos
    have hscale := mul_le_mul_of_nonneg_left hs hC.le
    linarith only [hN, hmul, hscale]
  have hpow : (2 : ℝ)^N ≤ Real.exp (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 N
    rwa [← Real.exp_nat_mul, mul_one] at h
  have hCe : C ≤ Real.exp C := by linarith only [Real.add_one_le_exp C]
  obtain ⟨n, es, hpath, hlen, hlower⟩ := hquad D hDn
  have hlenR : (es.length : ℝ) ≤ (2 : ℝ)^N := by
    change es.length ≤ 2 ^ N at hlen
    exact_mod_cast hlen
  have htop : carpool_greedy_tail_probability n es D ≤
      C * (es.length : ℝ) * Real.exp (-c * (D : ℝ)^3) :=
    hupper n es hpath D hDn
  have hcoef : C * (es.length : ℝ) ≤ Real.exp C * Real.exp (N : ℝ) :=
    mul_le_mul hCe (hlenR.trans hpow) (Nat.cast_nonneg es.length) (Real.exp_pos C).le
  apply (lt_irrefl (1 : ℝ))
  calc
    (1 : ℝ) ≤ (2 : ℝ)^N * carpool_greedy_tail_probability n es D := hlower
    _ ≤ (2 : ℝ)^N * (C * (es.length : ℝ) * Real.exp (-c * (D : ℝ)^3)) :=
      mul_le_mul_of_nonneg_left htop (by positivity)
    _ ≤ Real.exp (N : ℝ) *
        (Real.exp C * Real.exp (N : ℝ) * Real.exp (-c * (D : ℝ)^3)) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg es.length)) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) + (C + N + -c * (D : ℝ)^3)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hcube
    _ = 1 := Real.exp_zero

/-- The cubic-exponential tail conjecture for randomized greedy carpooling on repeated path edges is false. -/
theorem not_op_2130_repeated_path_greedy_sharp_cubic_exponential_tail :
    ¬ ((∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (edges : List (Fin n × Fin n))
        (_hpath : ∀ e ∈ edges, (SimpleGraph.pathGraph n).Adj e.1 e.2)
        (D : ℕ) (_hD : 1 ≤ D),
        let T := edges.length
        let high_discrepancy := Finset.univ.filter (fun r : Fin T → Bool =>
          D ≤ carpool_max_discrepancy n edges
            (carpool_greedy_orientations n edges (List.ofFn r)))
        ((high_discrepancy.card : ℝ) / (2 ^ T : ℝ)) ≤
          C * (T : ℝ) * Real.exp (-c * (D : ℝ) ^ 3)) ∧
    (∃ (C' : ℝ), 0 < C' ∧
      ∀ (D : ℕ) (_hD : 1 ≤ D),
        ∃ (edges : List (Fin (2 * D) × Fin (2 * D))),
          (∀ e ∈ edges, (SimpleGraph.pathGraph (2 * D)).Adj e.1 e.2) ∧
          edges.length ≤ D ^ 3 ∧
          let T := edges.length
          let high_discrepancy := Finset.univ.filter (fun r : Fin T → Bool =>
            D ≤ carpool_max_discrepancy (2 * D) edges
              (carpool_greedy_orientations (2 * D) edges (List.ofFn r)))
          Real.exp (-C' * (D : ℝ) ^ 3) ≤ ((high_discrepancy.card : ℝ) / (2 ^ T : ℝ)))) := by
  exact op2130_no_cubic_of_quadratic op2130_path_quadratic_witness

import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimePointRounding

/-!
# odd_prime_uniform_rounding

Topic: graphs   Node: b91269161031

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For each natural b there are a positive real ε and a natural M such that for any two real vectors x,y of length b with entries in [0,1] and each sum at least 1−ε, one can choose a positive natural m and a b by b matrix of naturals k totaling at least m. For each positive entry, kᵢⱼ ≤ M, 2kᵢⱼ − 1 + 1/4 < 2 m xᵢ yⱼ and both m xᵢ² and m yⱼ² exceed two.
-/

open Filter Topology in
theorem odd_prime_uniform_rounding (b : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ x y : Fin b → ℝ,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) →
      1 - ε ≤ ∑ i, x i → 1 - ε ≤ ∑ i, y i →
      ∃ m : ℕ, 0 < m ∧ ∃ k : Fin b → Fin b → ℕ, m ≤ ∑ i, ∑ j, k i j ∧
        ∀ i j, 0 < k i j → k i j ≤ M ∧
          2 * (k i j : ℝ) - 1 + 1/4 < 2 * m * x i * y j ∧
          2 < (m : ℝ) * x i ^ 2 ∧ 2 < (m : ℝ) * y j ^ 2 := by
  classical
  let good (M : ℕ) (x y : Fin b → ℝ) : Prop :=
    ∃ m : ℕ, 0 < m ∧ ∃ k : Fin b → Fin b → ℕ, m ≤ ∑ i, ∑ j, k i j ∧
      ∀ i j, 0 < k i j → k i j ≤ M ∧
        2 * (k i j : ℝ) - 1 + 1/4 < 2 * m * x i * y j ∧
        2 < (m : ℝ) * x i ^ 2 ∧ 2 < (m : ℝ) * y j ^ 2
  by_contra no
  have bad (N : ℕ) : ∃ x y : Fin b → ℝ,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      1 - 1 / ((N : ℝ) + 1) ≤ ∑ i, x i ∧
      1 - 1 / ((N : ℝ) + 1) ≤ ∑ i, y i ∧ ¬ good N x y := by
    by_contra h
    apply no
    refine ⟨1 / ((N : ℝ) + 1), by positivity, N, ?_⟩
    intro x y hx hy sx sy
    by_contra hxy
    exact h ⟨x, y, hx, hy, sx, sy, hxy⟩
  choose X Y hX hY sX sY badN using bad
  let z (n : ℕ) := (X n, Y n)
  have hz (n : ℕ) : z n ∈ Set.Icc 0 1 :=
    ⟨⟨fun i => (hX n i).1, fun j => (hY n j).1⟩,
      ⟨fun i => (hX n i).2, fun j => (hY n j).2⟩⟩
  obtain ⟨⟨x,y⟩, hxy, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq hz
  have hx (i : Fin b) : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨hxy.1.1 i, hxy.2.1 i⟩
  have hy (j : Fin b) : y j ∈ Set.Icc (0 : ℝ) 1 := ⟨hxy.1.2 j, hxy.2.2 j⟩
  have cx (i : Fin b) : Tendsto (fun n => X (φ n) i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mp lim.fst_nhds i
  have cy (j : Fin b) : Tendsto (fun n => Y (φ n) j) atTop (𝓝 (y j)) :=
    tendsto_pi_nhds.mp lim.snd_nhds j
  have low : Tendsto (fun n => 1 - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    have h : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h' : Tendsto (fun n => 1 - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub h
    simpa only [sub_zero] using h'
  have sx : 1 ≤ ∑ i, x i :=
    le_of_tendsto_of_tendsto' low (tendsto_finsetSum Finset.univ fun i _ => cx i)
      (fun n => sX (φ n))
  have sy : 1 ≤ ∑ i, y i :=
    le_of_tendsto_of_tendsto' low (tendsto_finsetSum Finset.univ fun i _ => cy i)
      (fun n => sY (φ n))
  obtain ⟨m, hm, k, hk, hstrict⟩ := odd_prime_point_rounding b x y hx hy sx sy
  have ev : ∀ᶠ n in atTop, ∀ i j, 0 < k i j → k i j ≤ φ n ∧
      2 * (k i j : ℝ) - 1 + 1/4 < 2 * m * X (φ n) i * Y (φ n) j ∧
      2 < (m : ℝ) * X (φ n) i ^ 2 ∧ 2 < (m : ℝ) * Y (φ n) j ^ 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : 0 < k i j
    · obtain ⟨ha, hb, hc⟩ := hstrict i j h
      try push_cast at ha ⊢
      have a := ((cx i).const_mul (2 * (m : ℝ))).mul (cy j)
      have c := ((cx i).pow 2).const_mul (m : ℝ)
      have d := ((cy j).pow 2).const_mul (m : ℝ)
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (k i j)),
        a.eventually (Ioi_mem_nhds ha), c.eventually (Ioi_mem_nhds hb),
        d.eventually (Ioi_mem_nhds hc)] with n hn h₁ h₂ h₃
      exact fun _ => ⟨hn, h₁, h₂, h₃⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n, hn⟩ := ev.exists
  exact badN (φ n) ⟨m, hm, k, hk, hn⟩

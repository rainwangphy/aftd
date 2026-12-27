import AFTD.Prelude

/-!
# mixed_manna_approximate_support

Topic: fair_division   Node: 763ee519b4bc

Provenance: helper lemma. OP-13, arXiv:1807.10684. Compactness step for the log weight grid.

For any finite real table for three agents and any real bound B there is a positive tolerance δ such that at every log weight vector s in the box from 0 to B, every agent within δ of the highest exponentially weighted value of any item is an exact maximizer for it under a single common positive weight vector w.
-/

open Filter Topology

theorem mixed_manna_approximate_support (m : ℕ) (v : Fin 3 → Fin m → ℝ) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Fin 3 → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ B) →
      ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ ∀ i x,
        (∀ j, Real.exp (s j) * v j x ≤ Real.exp (s i) * v i x + δ) →
        ∀ j, w j * v j x ≤ w i * v i x := by
  by_contra bad
  push Not at bad
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  choose s hs hbad using fun n : ℕ => bad (d n) (by unfold d; positivity)
  have hbox (n : ℕ) : s n ∈ Set.Icc (fun _ => 0) (fun _ => B) :=
    ⟨fun i => (hs n i).1, fun i => (hs n i).2⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hbox
  have hd : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlim (i : Fin 3) (x : Fin m) :
      Tendsto (fun n => Real.exp (s (φ n) i) * v i x) atTop (𝓝 (Real.exp (t i) * v i x)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ht i)).mul_const _
  -- Every strict comparison at the limit eventually has gap greater than the tolerance.
  have hall : ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 3) (x : Fin m) (j : Fin 3),
      Real.exp (s (φ n) j) * v j x ≤ Real.exp (s (φ n) i) * v i x + d (φ n) →
      Real.exp (t j) * v j x ≤ Real.exp (t i) * v i x := by
    refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun j => ?_
    by_cases h : Real.exp (t j) * v j x ≤ Real.exp (t i) * v i x
    · exact Eventually.of_forall fun _ _ => h
    · have gap := ((hlim i x).add hd).eventually_lt (hlim j x) (by simpa using lt_of_not_ge h)
      exact gap.mono fun _ hlt hle => (hlt.not_ge hle).elim
  obtain ⟨n, hn⟩ := hall.exists
  obtain ⟨i, x, hnear, j, hlt⟩ := hbad (φ n) (fun i => Real.exp (t i)) (fun i => Real.exp_pos _)
  exact hlt.not_ge (hn i x j (hnear j))

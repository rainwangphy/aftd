import AFTD.Prelude
import AFTD.Kb.Physics.CradleThreeGapResonantScales
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_three_gap_unique_exception

Topic: classical_mechanics   Node: 26db41cf0e46

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For the cap-three harmonic grid with M≥1024, if every branch value is zero or one and satisfies its side of the phase threshold with error at most M⁻⁴, then the relaxed rule holds and at most one branch differs from the exact threshold. Use CradleTightTurn.close on any two exceptions.
-/

theorem cradle_three_gap_unique_exception {M : ℕ} (pm : 1024 ≤ M) (τ : ℝ) (r : ℤ → ℤ)
    (ok : ∀ j ∈ CradleSmallTurn.inner M, (r j=0 ∨ r j=1) ∧
      (if r j=0 then CradleSmallTurn.h j-2*τ else 2*τ-CradleSmallTurn.h j) ≤ 1/(M:ℝ)^4) :
    (∀ j ∈ CradleSmallTurn.inner M, CradleSmallTurn.rule τ r j) ∧
    ((CradleSmallTurn.inner M).filter (fun j => r j ≠ CradleSmallTurn.step τ j)).card ≤ 1 := by
  have hM : (1024 : ℝ) ≤ (M : ℝ) := by exact_mod_cast pm
  have h_bound : (1 / (M:ℝ)^4 : ℝ) ≤ 1 / 100 := by
    have h_num : (1 / (M:ℝ)^4 : ℝ) ≤ 1 / 1024^4 := by gcongr
    have h_calc : (1 / 1024^4 : ℝ) ≤ 1 / 100 := by norm_num
    exact h_num.trans h_calc
  constructor
  · intro j hj
    rcases ok j hj with ⟨hr, hdiff⟩
    dsimp [CradleSmallTurn.rule]
    cases hr with
    | inl h0 =>
      left
      refine ⟨h0, ?_⟩
      rw [if_pos h0] at hdiff
      linarith
    | inr h1 =>
      right
      refine ⟨h1, ?_⟩
      have hne : r j ≠ 0 := by rw [h1]; decide
      rw [if_neg hne] at hdiff
      linarith
  · rw [Finset.card_le_one_iff]
    intro i j hi hj
    rw [Finset.mem_filter] at hi hj
    rcases hi with ⟨hi_in, hi_ne⟩
    rcases hj with ⟨hj_in, hj_ne⟩
    have h_abs (k : ℤ) (hk : k ∈ CradleSmallTurn.inner M) : |(k : ℝ)| ≤ (M : ℝ) := by
      dsimp [CradleSmallTurn.inner] at hk
      rw [Finset.mem_erase, Finset.mem_Ioo] at hk
      rcases hk with ⟨_, h1, h2⟩
      rw [abs_le]
      exact ⟨by exact_mod_cast (le_of_lt h1), by exact_mod_cast (le_of_lt h2)⟩
    have h_close (k : ℤ) (hk : k ∈ CradleSmallTurn.inner M) (hne : r k ≠ CradleSmallTurn.step τ k) :
        |2 * τ - CradleSmallTurn.h k| ≤ 1 / (M : ℝ)^4 := by
      rcases ok k hk with ⟨hr, hdiff⟩
      dsimp [CradleSmallTurn.step] at hne
      split_ifs at hne with hlt
      · cases hr with
        | inl h0 => contradiction
        | inr h1 =>
          have : r k ≠ 0 := by rw [h1]; decide
          rw [if_neg this] at hdiff
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
      · have hge : 2 * τ ≤ CradleSmallTurn.h k := not_lt.mp hlt
        cases hr with
        | inl h0 =>
          rw [if_pos h0] at hdiff
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        | inr h1 => contradiction
    exact CradleTightTurn.close τ (M : ℝ) hM (h_abs i hi_in) (h_abs j hj_in)
      (h_close i hi_in hi_ne) (h_close j hj_in hj_ne)

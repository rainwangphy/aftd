import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelPhi
import AFTD.Kb.Tcs.PinwheelDelta
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_delta_three_strict_inequality

Topic: combinatorics   Node: 752825aa770c

Provenance: formalization of a published result. Source: arXiv:2612.45509 Remark 5.1

The supremum pinwheel_delta 3 of densities of finite positive integer instances that cannot cover 3 consecutive slots is strictly less than pinwheel_phi 1 - pinwheel_phi 3.
-/

lemma pinwheel_delta_three_strict_inequality_phi_summable (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun j : ℕ => (1 : ℝ) / ((2 : ℝ) ^ j * (N : ℝ) + 1)) := by
  have hgeom : Summable (fun j : ℕ => ((1 : ℝ) / 2) ^ j) := summable_geometric_of_lt_one (by linarith) (by linarith)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hgeom
  intro j
  have hpos : 0 < (2 : ℝ) ^ j := by positivity
  have hdenom : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j * (N : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hpos hdenom

lemma pinwheel_delta_three_strict_inequality_phi_diff_pos (j : ℕ) :
    0 ≤ (1 : ℝ) / ((2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1) - 1 / ((2 : ℝ) ^ j * ((3 : ℕ) : ℝ) + 1) := by
  have h1 : 0 < (2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1 := by positivity
  have hle : (2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ j * ((3 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    have h1e : ((1 : ℕ) : ℝ) = 1 := by norm_num
    have h3e : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h1e, h3e]
    nlinarith
  have h_div := one_div_le_one_div_of_le h1 hle
  exact sub_nonneg.mpr h_div

lemma pinwheel_delta_three_strict_inequality_phi_diff_gt :
    (2 : ℝ) / 3 < pinwheel_phi 1 - pinwheel_phi 3 := by
  unfold pinwheel_phi
  have hf : Summable (fun j : ℕ => (1 : ℝ) / ((2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1)) :=
    pinwheel_delta_three_strict_inequality_phi_summable 1 (by norm_num)
  have hg : Summable (fun j : ℕ => (1 : ℝ) / ((2 : ℝ) ^ j * ((3 : ℕ) : ℝ) + 1)) :=
    pinwheel_delta_three_strict_inequality_phi_summable 3 (by norm_num)
  rw [← Summable.tsum_sub hf hg]
  set d := fun j : ℕ => (1 : ℝ) / ((2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1) - 1 / ((2 : ℝ) ^ j * ((3 : ℕ) : ℝ) + 1)
  have hd_pos : ∀ j, 0 ≤ d j := fun j => pinwheel_delta_three_strict_inequality_phi_diff_pos j
  have hd_summable : Summable d := Summable.sub hf hg
  have hd5 : 0 < d 5 := by
    dsimp [d]
    norm_num
  have hsum_lt : ∑ j ∈ Finset.range 5, d j < ∑' j, d j := by
    have h_ins : ∑ j ∈ insert 5 (Finset.range 5), d j ≤ ∑' j, d j :=
      Summable.sum_le_tsum (insert 5 (Finset.range 5)) (fun j _ => hd_pos j) hd_summable
    rw [Finset.sum_insert (by simp)] at h_ins
    linarith
  have hval : (2 : ℝ) / 3 < ∑ j ∈ Finset.range 5, d j := by
    change (2 : ℝ) / 3 < ∑ j ∈ Finset.range 5,
      ((1 : ℝ) / ((2 : ℝ) ^ j * ((1 : ℕ) : ℝ) + 1) - 1 / ((2 : ℝ) ^ j * ((3 : ℕ) : ℝ) + 1))
    repeat rw [Finset.sum_range_succ]
    rw [Finset.range_zero, Finset.sum_empty]
    norm_num
  exact gt_trans hsum_lt hval

lemma pinwheel_delta_three_strict_inequality_nonempty :
    ( { D : ℝ | ∃ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) ∧ ¬ pinwheel_covers a 3 ∧ D = ∑ i, (1 : ℝ) / a i } : Set ℝ ).Nonempty := by
  use (1 : ℝ) / 3
  dsimp
  refine ⟨1, fun _ => 3, fun _ => by norm_num, ?_, ?_⟩
  · intro ⟨f, hf⟩
    have hlt : (0 : Fin 3) < 1 := by decide
    have heq : f 0 = f 1 := Subsingleton.elim (f 0) (f 1)
    have hle := hf 0 1 hlt heq
    change 3 ≤ 1 - 0 at hle
    omega
  · simp

lemma pinwheel_delta_three_strict_inequality_covers_ge_three {m : ℕ} (hm : 3 ≤ m) (a : Fin m → ℕ) :
    pinwheel_covers a 3 := by
  unfold pinwheel_covers
  let f : Fin 3 → Fin m := fun t => ⟨t.val, by omega⟩
  use f
  intro t u htu heq
  exfalso
  have heq_val : (f t).val = (f u).val := by rw [heq]
  dsimp [f] at heq_val
  have : t.val < u.val := htu
  omega

lemma pinwheel_delta_three_strict_inequality_covers_one_of_eq_one (a : Fin 1 → ℕ) (ha : a 0 = 1) :
    pinwheel_covers a 3 := by
  unfold pinwheel_covers
  use fun _ => 0
  intro t u htu _
  have htu_val : t.val < u.val := htu
  rw [ha]
  change 1 ≤ (u : ℕ) - (t : ℕ)
  omega

lemma pinwheel_delta_three_strict_inequality_density_one (a : Fin 1 → ℕ) (hpos : ∀ i, 0 < a i) (hfail : ¬ pinwheel_covers a 3) :
    (∑ i : Fin 1, (1 : ℝ) / a i) ≤ 2 / 3 := by
  have ha0 : 2 ≤ a 0 := by
    by_contra! h
    have : a 0 = 1 := by
      have := hpos 0
      omega
    exact hfail (pinwheel_delta_three_strict_inequality_covers_one_of_eq_one a this)
  simp only [Fin.sum_univ_one]
  have : (2 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast ha0
  have : (0 : ℝ) < (a 0 : ℝ) := by positivity
  have h1 : (1 : ℝ) / (a 0 : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div this (by norm_num)]
    exact_mod_cast ha0
  linarith

lemma pinwheel_delta_three_strict_inequality_covers_two_le_two_zero (a : Fin 2 → ℕ) (ha : a 0 ≤ 2) :
    pinwheel_covers a 3 := by
  unfold pinwheel_covers
  use ![(0 : Fin 2), 1, 0]
  intro t u htu heq
  fin_cases t <;> fin_cases u
  · exfalso; revert htu; decide
  · exfalso; revert heq; decide
  · simpa using ha
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide
  · exfalso; revert heq; decide
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide

lemma pinwheel_delta_three_strict_inequality_covers_two_le_two_one (a : Fin 2 → ℕ) (ha : a 1 ≤ 2) :
    pinwheel_covers a 3 := by
  unfold pinwheel_covers
  use ![(1 : Fin 2), 0, 1]
  intro t u htu heq
  fin_cases t <;> fin_cases u
  · exfalso; revert htu; decide
  · exfalso; revert heq; decide
  · simpa using ha
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide
  · exfalso; revert heq; decide
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide
  · exfalso; revert htu; decide

lemma pinwheel_delta_three_strict_inequality_density_two (a : Fin 2 → ℕ) (_hpos : ∀ i, 0 < a i) (hfail : ¬ pinwheel_covers a 3) :
    (∑ i : Fin 2, (1 : ℝ) / a i) ≤ 2 / 3 := by
  have ha0 : 3 ≤ a 0 := by
    by_contra! h
    exact hfail (pinwheel_delta_three_strict_inequality_covers_two_le_two_zero a (by omega))
  have ha1 : 3 ≤ a 1 := by
    by_contra! h
    exact hfail (pinwheel_delta_three_strict_inequality_covers_two_le_two_one a (by omega))
  rw [Fin.sum_univ_two]
  have h0_pos : (0 : ℝ) < a 0 := by positivity
  have h1_pos : (0 : ℝ) < a 1 := by positivity
  have h0_le : (3 : ℝ) ≤ a 0 := by exact_mod_cast ha0
  have h1_le : (3 : ℝ) ≤ a 1 := by exact_mod_cast ha1
  have hd0 : (1 : ℝ) / a 0 ≤ 1 / 3 := (one_div_le_one_div h0_pos (by norm_num)).mpr h0_le
  have hd1 : (1 : ℝ) / a 1 ≤ 1 / 3 := (one_div_le_one_div h1_pos (by norm_num)).mpr h1_le
  linarith

lemma pinwheel_delta_three_strict_inequality_density_le_two_thirds {m : ℕ} (a : Fin m → ℕ) (hpos : ∀ i, 0 < a i) (hfail : ¬ pinwheel_covers a 3) :
    (∑ i : Fin m, (1 : ℝ) / a i) ≤ 2 / 3 := by
  rcases lt_trichotomy m 3 with hm | rfl | hm
  · interval_cases m
    · simp; norm_num
    · exact pinwheel_delta_three_strict_inequality_density_one a hpos hfail
    · exact pinwheel_delta_three_strict_inequality_density_two a hpos hfail
  · exfalso; exact hfail (pinwheel_delta_three_strict_inequality_covers_ge_three (by omega) a)
  · exfalso; exact hfail (pinwheel_delta_three_strict_inequality_covers_ge_three (by omega) a)

lemma pinwheel_delta_three_strict_inequality_delta_le_two_thirds :
    pinwheel_delta 3 ≤ 2 / 3 := by
  unfold pinwheel_delta
  apply csSup_le pinwheel_delta_three_strict_inequality_nonempty
  rintro D ⟨m, a, hpos, hfail, rfl⟩
  exact pinwheel_delta_three_strict_inequality_density_le_two_thirds a hpos hfail

/-- The bound Delta(N) <= Phi(1) - Phi(N) is strictly slack at N = 3. -/
theorem pinwheel_delta_three_strict_inequality :
    pinwheel_delta 3 < pinwheel_phi 1 - pinwheel_phi 3 := lt_of_le_of_lt
    pinwheel_delta_three_strict_inequality_delta_le_two_thirds
    pinwheel_delta_three_strict_inequality_phi_diff_gt

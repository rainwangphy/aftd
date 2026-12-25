import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedKArcConnectedRho
import AFTD.Kb.Tcs.DirectedMultigraphInstance
import AFTD.Kb.Tcs.DirectedMultigraphOptVal
import AFTD.Kb.Tcs.DirectedMultigraphLpOpt
import AFTD.Kb.Tcs.DeltaPlus

/-!
# directed_k_arc_connected_rho_le_rho_one

Topic: approximation   Node: 76db553f51a0

Provenance: formalization of a published result. Source: arXiv:1004.1917

For every natural number `k : ℕ` with `1 ≤ k`, the integrality gap `directed_k_arc_connected_rho k` is at most `directed_k_arc_connected_rho 1`.
-/

open scoped Pointwise

lemma directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k) :
    directed_multigraph_lp_opt I k = (k : ℝ) * directed_multigraph_lp_opt I 1 := by
  unfold directed_multigraph_lp_opt
  let F1 : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℝ,
        (∀ a ∈ I.arcs, 0 ≤ z a) ∧
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          ((1 : ℕ) : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * z a}
  let Fk : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℝ,
        (∀ a ∈ I.arcs, 0 ≤ z a) ∧
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          (k : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * z a}
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hset : Fk = (k : ℝ) • F1 := by
    ext c
    constructor
    · rintro ⟨z, hzarc, hzcut, rfl⟩
      refine ⟨∑ a ∈ I.arcs, I.cost a * (z a / (k : ℝ)), ?_, ?_⟩
      · refine ⟨fun a => z a / (k : ℝ), ?_, ?_, rfl⟩
        · intro a ha
          exact div_nonneg (hzarc a ha) (le_of_lt hkpos)
        · intro S hS hSne
          have h := hzcut S hS hSne
          rw [← Finset.sum_div]
          rw [le_div_iff₀ hkpos]
          simpa using h
      · simp only [smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        field_simp [ne_of_gt hkpos]
    · rintro ⟨y, ⟨w, hwarc, hwcut, rfl⟩, rfl⟩
      refine ⟨fun a => (k : ℝ) * w a, ?_, ?_, ?_⟩
      · intro a ha
        exact mul_nonneg (le_of_lt hkpos) (hwarc a ha)
      · intro S hS hSne
        have h := hwcut S hS hSne
        have h' : (1 : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, w a := by simpa using h
        rw [← Finset.mul_sum]
        calc (k : ℝ) = (k : ℝ) * 1 := by ring
          _ ≤ (k : ℝ) * ∑ a ∈ delta_plus I.arcs S, w a :=
              mul_le_mul_of_nonneg_left h' (le_of_lt hkpos)
      · simp only [smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
  change sInf Fk = (k : ℝ) * sInf F1
  rw [hset, Real.sInf_smul_of_nonneg (le_of_lt hkpos), smul_eq_mul]

lemma directed_k_arc_connected_rho_le_rho_one_opt_val_le_mul
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k) :
    directed_multigraph_opt_val I k ≤ (k : ℝ) * directed_multigraph_opt_val I 1 := by
  unfold directed_multigraph_opt_val
  let G1 : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℕ,
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          (1 : ℕ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * (z a : ℝ)}
  let Gk : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℕ,
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          k ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * (z a : ℝ)}
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hG1_nonempty : G1.Nonempty := by
    refine ⟨∑ a ∈ I.arcs, I.cost a * ((1 : ℕ) : ℝ), ?_⟩
    refine ⟨fun _ => 1, ?_, rfl⟩
    intro S hS hSne
    obtain ⟨a, ha, has, hat⟩ := I.strongly_connected S hS hSne
    have hmem : a ∈ delta_plus I.arcs S := by
      simp [delta_plus, ha, has, hat]
    have hsum : 1 ≤ ∑ x ∈ delta_plus I.arcs S, (1 : ℕ) := by
      have hpos : 0 < (delta_plus I.arcs S).card :=
        Finset.card_pos.mpr ⟨a, hmem⟩
      simpa using hpos
    exact hsum
  have hsub : (k : ℝ) • G1 ⊆ Gk := by
    rintro c ⟨y, ⟨w, hwcut, rfl⟩, rfl⟩
    refine ⟨fun a => k * w a, ?_, ?_⟩
    · intro S hS hSne
      have h := hwcut S hS hSne
      rw [← Finset.mul_sum]
      simpa using Nat.mul_le_mul_left k h
    · simp only [smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Nat.cast_mul]
      ring
  have hGk_bdd : BddBelow Gk := by
    refine ⟨0, ?_⟩
    rintro c ⟨z, -, rfl⟩
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (I.cost_nonneg a ha) (Nat.cast_nonneg (z a))
  have hH_nonempty : ((k : ℝ) • G1).Nonempty := by
    obtain ⟨y, hy⟩ := hG1_nonempty
    exact ⟨(k : ℝ) • y, ⟨y, hy, rfl⟩⟩
  have h1 : sInf Gk ≤ sInf ((k : ℝ) • G1) :=
    csInf_le_csInf hGk_bdd hH_nonempty hsub
  have h2 : sInf ((k : ℝ) • G1) = (k : ℝ) * sInf G1 := by
    rw [Real.sInf_smul_of_nonneg (le_of_lt hkpos), smul_eq_mul]
  change sInf Gk ≤ (k : ℝ) * sInf G1
  simpa [h2] using h1

lemma directed_k_arc_connected_rho_le_rho_one_opt_val_one_le
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k) :
    directed_multigraph_opt_val I 1 ≤ directed_multigraph_opt_val I k := by
  unfold directed_multigraph_opt_val
  let G1 : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℕ,
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          (1 : ℕ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * (z a : ℝ)}
  let Gk : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℕ,
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          k ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * (z a : ℝ)}
  have hsub : Gk ⊆ G1 := by
    rintro c ⟨z, hzcut, rfl⟩
    refine ⟨z, ?_, rfl⟩
    intro S hS hSne
    exact le_trans hk (hzcut S hS hSne)
  have hGk_nonempty : Gk.Nonempty := by
    refine ⟨∑ a ∈ I.arcs, I.cost a * (k : ℝ), ?_⟩
    refine ⟨fun _ => k, ?_, rfl⟩
    intro S hS hSne
    obtain ⟨a, ha, has, hat⟩ := I.strongly_connected S hS hSne
    have hmem : a ∈ delta_plus I.arcs S := by
      simp [delta_plus, ha, has, hat]
    have hpos : 1 ≤ (delta_plus I.arcs S).card :=
      Finset.card_pos.mpr ⟨a, hmem⟩
    have hsum : ∑ x ∈ delta_plus I.arcs S, k = k * (delta_plus I.arcs S).card := by
      rw [Finset.sum_const, Nat.mul_comm]
      simp
    rw [hsum]
    simpa using Nat.mul_le_mul_left k hpos
  have hG1_bdd : BddBelow G1 := by
    refine ⟨0, ?_⟩
    rintro c ⟨z, -, rfl⟩
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (I.cost_nonneg a ha) (Nat.cast_nonneg (z a))
  have h1 : sInf G1 ≤ sInf Gk := csInf_le_csInf hG1_bdd hGk_nonempty hsub
  change sInf G1 ≤ sInf Gk
  exact h1

def directed_k_arc_connected_rho_le_rho_one_witness_instance : DirectedMultigraphInstance where
  n := 2
  hn := by decide
  arcs := Finset.univ
  strongly_connected := by
    intro S hS hSne
    obtain ⟨x, hx⟩ := hS
    have hnot : ∃ y : Fin 2, y ∉ S := by
      by_contra h
      have hall : ∀ y : Fin 2, y ∈ S := by
        intro y
        by_contra hy
        exact h ⟨y, hy⟩
      exact hSne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hnot
    exact ⟨(x, y), by simp, hx, hy⟩
  cost := fun _ => 1
  cost_nonneg := by intro a ha; norm_num

lemma directed_k_arc_connected_rho_le_rho_one_witness_lp_pos
    (k : ℕ) (hk : 1 ≤ k) :
    0 < directed_multigraph_lp_opt directed_k_arc_connected_rho_le_rho_one_witness_instance k := by
  unfold directed_multigraph_lp_opt
  let I := directed_k_arc_connected_rho_le_rho_one_witness_instance
  let F : Set ℝ := {c |
      ∃ z : (Fin I.n × Fin I.n) → ℝ,
        (∀ a ∈ I.arcs, 0 ≤ z a) ∧
        (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
          (k : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
        c = ∑ a ∈ I.arcs, I.cost a * z a}
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hF_nonempty : F.Nonempty := by
    refine ⟨∑ a ∈ I.arcs, I.cost a * (k : ℝ), ?_⟩
    refine ⟨fun _ => (k : ℝ), ?_, ?_, rfl⟩
    · intro a ha
      exact hk_nonneg
    · intro S hS hSne
      obtain ⟨a, ha, has, hat⟩ := I.strongly_connected S hS hSne
      have hmem : a ∈ delta_plus I.arcs S := by
        simp [delta_plus, ha, has, hat]
      have hcard : 1 ≤ (delta_plus I.arcs S).card := Finset.card_pos.mpr ⟨a, hmem⟩
      have hsum : ∑ x ∈ delta_plus I.arcs S, (k : ℝ) =
          (delta_plus I.arcs S).card * (k : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcardR : (1 : ℝ) ≤ ((delta_plus I.arcs S).card : ℝ) := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hcardR hk_nonneg
  have hlower : (k : ℝ) ≤ sInf F := by
    apply le_csInf hF_nonempty
    rintro c ⟨z, hzarc, hzcut, rfl⟩
    have hv0lt : (0 : ℕ) < I.n := lt_of_lt_of_le (by decide) I.hn
    have hv1lt : (1 : ℕ) < I.n := lt_of_lt_of_le (by decide) I.hn
    let v0 : Fin I.n := ⟨0, hv0lt⟩
    let v1 : Fin I.n := ⟨1, hv1lt⟩
    let S0 : Finset (Fin I.n) := {v0}
    have hS0_nonempty : S0.Nonempty := by simp [S0]
    have hv1_notin : v1 ∉ S0 := by
      intro h
      have heq : v1 = v0 := by simpa [S0] using h
      have hval : (v1 : ℕ) = (v0 : ℕ) := congrArg Fin.val heq
      simp [v1, v0] at hval
    have hS0_ne : S0 ≠ Finset.univ := by
      intro h
      exact hv1_notin (by simp [h])
    have hcut := hzcut S0 hS0_nonempty hS0_ne
    have hsub : delta_plus I.arcs S0 ⊆ I.arcs := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    have hnonneg : ∀ x ∈ I.arcs, x ∉ delta_plus I.arcs S0 → 0 ≤ z x := by
      intro x hx _
      exact hzarc x hx
    have hsum_le : ∑ a ∈ delta_plus I.arcs S0, z a ≤ ∑ a ∈ I.arcs, z a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    have hcost : ∑ a ∈ I.arcs, I.cost a * z a = ∑ a ∈ I.arcs, z a := by
      simp [I, directed_k_arc_connected_rho_le_rho_one_witness_instance]
    exact le_trans (le_trans hcut hsum_le) (le_of_eq hcost.symm)
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  exact lt_of_lt_of_le hkpos hlower

lemma directed_k_arc_connected_rho_le_rho_one_lp_one_pos
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < directed_multigraph_lp_opt I k) :
    0 < directed_multigraph_lp_opt I 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  by_contra h
  have hle : directed_multigraph_lp_opt I 1 ≤ 0 := le_of_not_gt h
  have hmul : (k : ℝ) * directed_multigraph_lp_opt I 1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hkpos) hle
  rw [directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I hk] at hpos
  linarith

lemma directed_k_arc_connected_rho_le_rho_one_ratio_le
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k)
    (hpos1 : 0 < directed_multigraph_lp_opt I 1) :
    directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k ≤
      directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlp := directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I hk
  have hden : 0 < (k : ℝ) * directed_multigraph_lp_opt I 1 :=
    mul_pos hkpos hpos1
  have hnum := directed_k_arc_connected_rho_le_rho_one_opt_val_le_mul I hk
  calc
    directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k
        = directed_multigraph_opt_val I k /
            ((k : ℝ) * directed_multigraph_lp_opt I 1) := by rw [hlp]
    _ ≤ ((k : ℝ) * directed_multigraph_opt_val I 1) /
            ((k : ℝ) * directed_multigraph_lp_opt I 1) :=
          (div_le_div_iff_of_pos_right hden).mpr hnum
    _ = directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1 := by
          field_simp [ne_of_gt hkpos, ne_of_gt hpos1]

lemma directed_k_arc_connected_rho_le_rho_one_ratio_one_le_mul
    (I : DirectedMultigraphInstance) {k : ℕ} (hk : 1 ≤ k)
    (hpos1 : 0 < directed_multigraph_lp_opt I 1) :
    directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1 ≤
      (k : ℝ) * (directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlp := directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I hk
  have hposk : 0 < directed_multigraph_lp_opt I k := by
    rw [hlp]
    exact mul_pos hkpos hpos1
  have hnum := directed_k_arc_connected_rho_le_rho_one_opt_val_one_le I hk
  calc
    directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1
        = (k : ℝ) *
            (directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I k) := by
          rw [hlp]
          field_simp [ne_of_gt hkpos, ne_of_gt hpos1]
    _ ≤ (k : ℝ) *
          (directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_iff_of_pos_right hposk).mpr hnum) (le_of_lt hkpos)

/-- For every k ≥ 1, the integrality gap rho_k is at most rho_1. -/
theorem directed_k_arc_connected_rho_le_rho_one (k : ℕ) (hk : 1 ≤ k) :
    directed_k_arc_connected_rho k ≤ directed_k_arc_connected_rho 1 := by
  unfold directed_k_arc_connected_rho
  let S1 : Set ℝ := {r |
    ∃ I : DirectedMultigraphInstance, 0 < directed_multigraph_lp_opt I 1 ∧
      r = directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1}
  let Sk : Set ℝ := {r |
    ∃ I : DirectedMultigraphInstance, 0 < directed_multigraph_lp_opt I k ∧
      r = directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k}
  change sSup Sk ≤ sSup S1
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hSk_nonempty : Sk.Nonempty := by
    refine ⟨directed_multigraph_opt_val directed_k_arc_connected_rho_le_rho_one_witness_instance k /
        directed_multigraph_lp_opt directed_k_arc_connected_rho_le_rho_one_witness_instance k, ?_⟩
    exact ⟨directed_k_arc_connected_rho_le_rho_one_witness_instance,
      directed_k_arc_connected_rho_le_rho_one_witness_lp_pos k hk, rfl⟩
  by_cases hb : BddAbove S1
  · apply csSup_le hSk_nonempty
    intro r hr
    rcases hr with ⟨I, hposk, rfl⟩
    have hpos1 := directed_k_arc_connected_rho_le_rho_one_lp_one_pos I hk hposk
    have hratio_le := directed_k_arc_connected_rho_le_rho_one_ratio_le I hk hpos1
    have hmem1 : directed_multigraph_opt_val I 1 / directed_multigraph_lp_opt I 1 ∈ S1 :=
      ⟨I, hpos1, rfl⟩
    exact le_trans hratio_le (le_csSup hb hmem1)
  · have hSk_nbdd : ¬ BddAbove Sk := by
      intro hsk
      obtain ⟨M, hM⟩ := hsk
      apply hb
      refine ⟨(k : ℝ) * M, ?_⟩
      intro r hr
      rcases hr with ⟨I, hpos1, rfl⟩
      have hposk : 0 < directed_multigraph_lp_opt I k := by
        rw [directed_k_arc_connected_rho_le_rho_one_lp_opt_eq_mul I hk]
        exact mul_pos hkpos hpos1
      have hmemk : directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k ∈ Sk :=
        ⟨I, hposk, rfl⟩
      have hr_bound := hM hmemk
      have hr1_le := directed_k_arc_connected_rho_le_rho_one_ratio_one_le_mul I hk hpos1
      exact le_trans hr1_le (mul_le_mul_of_nonneg_left hr_bound (le_of_lt hkpos))
    rw [Real.sSup_of_not_bddAbove hSk_nbdd, Real.sSup_of_not_bddAbove hb]

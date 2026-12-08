import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanHigherEarlierWindowDowncrossing
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_same_height_band_one_matching

Topic: combinatorics   Node: d298ad54d62e

Provenance: helper lemma.

Witnessed up-steps departing at a single fixed height admit distinct down-steps within their shortest witness windows and within one height unit.
-/

theorem recaman_same_height_band_one_matching_downcrossing (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (s : Fin (N+1)) (t : Fin N)
    (hw : finite_walk_witness u s t) :
    ∃ j : Fin N, s ≤ j.castSucc ∧ j < t ∧
      u j.castSucc = u s ∧ u j.succ = u s - 1 := by
  have hsum := hw.2.2
  have hlt : s < t.castSucc := hw.1
  by_contra! hcontra
  have hall_ge : ∀ i ∈ Finset.Ico s t.castSucc, 0 ≤ u i - u s := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    by_contra! hlt_us
    have h_si : s < i := by
      have : s ≤ i := hi.1
      cases lt_or_eq_of_le this with
      | inl h => exact h
      | inr h => subst h; linarith
    have hlt' : u i < u s := by linarith
    obtain ⟨j, hsb_le, hsa_lt, hj_eq, hj_succ_eq⟩ :=
      recaman_higher_earlier_window_downcrossing_helper N u hu s i h_si hlt'
    have hj_lt_t : j < t := by
      have hj1 : j.val = j.castSucc.val := rfl
      have hj2 : j.castSucc.val < i.val := hsa_lt
      have hi2 : i.val < t.castSucc.val := hi.2
      have ht2 : t.castSucc.val = t.val := rfl
      exact Fin.lt_def.2 (by omega)
    exact hcontra j hsb_le hj_lt_t hj_eq hj_succ_eq
  have hsum_ge : 0 ≤ ∑ i ∈ Finset.Ico s t.castSucc, (u i - u s) :=
    Finset.sum_nonneg hall_ge
  rw [hsum] at hsum_ge
  norm_num at hsum_ge

open Classical in
theorem recaman_same_height_band_one_matching_exists_descent (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (t : Fin N)
    (ht : t ∈ finite_walk_witnessed_up_steps u) :
    ∃ j : Fin N,
      j ∈ finite_walk_down_steps u ∧ j < t ∧
      |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
      ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ j.castSucc := by
  have ht_wit : ∃ s, finite_walk_witness u s t := by
    simp [finite_walk_witnessed_up_steps] at ht
    exact ht.2
  obtain ⟨s0, hs0⟩ := ht_wit
  let W : Finset (Fin (N+1)) := Finset.filter (fun s => finite_walk_witness u s t) Finset.univ
  have hW_ne : W.Nonempty := ⟨s0, by simp [W, hs0]⟩
  let s_max := W.max' hW_ne
  have hs_max_mem : s_max ∈ W := Finset.max'_mem W hW_ne
  have hs_max_wit : finite_walk_witness u s_max t := by
    simp [W] at hs_max_mem; exact hs_max_mem
  have hs_max_le : ∀ s, finite_walk_witness u s t → s ≤ s_max := by
    intro s hs
    have hs_mem : s ∈ W := by simp [W, hs]
    exact Finset.le_max' W s hs_mem
  obtain ⟨j, hj_sb, hj_lt, hj_u, hj_succ⟩ :=
    recaman_same_height_band_one_matching_downcrossing N u hu s_max t hs_max_wit
  refine ⟨j, ?_, hj_lt, ?_, ?_⟩
  · simp [finite_walk_down_steps]
    rw [hj_u, hj_succ]
  · have hu_t : u t.castSucc = u s_max + 1 := hs_max_wit.2.1
    rw [hj_u, hu_t]
    ring_nf
    norm_num
  · intro s hs
    exact le_trans (hs_max_le s hs) hj_sb

open Classical in
theorem recaman_same_height_band_one_matching_exists_descent_between (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (q : ℤ) (i t : Fin N)
    (hi : i ∈ finite_walk_witnessed_up_steps u)
    (ht : t ∈ finite_walk_witnessed_up_steps u)
    (hit : i < t)
    (hq_i : u i.castSucc = q)
    (hq_t : u t.castSucc = q) :
    ∃ j : Fin N,
      j ∈ finite_walk_down_steps u ∧ i < j ∧ j < t ∧
      |u j.castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
      ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ j.castSucc := by
  have ht_wit : ∃ s, finite_walk_witness u s t := by
    simp [finite_walk_witnessed_up_steps] at ht
    exact ht.2
  obtain ⟨s0, hs0⟩ := ht_wit
  let W : Finset (Fin (N+1)) := Finset.filter (fun s => finite_walk_witness u s t) Finset.univ
  have hW_ne : W.Nonempty := ⟨s0, by simp [W, hs0]⟩
  let s_max := W.max' hW_ne
  have hs_max_mem : s_max ∈ W := Finset.max'_mem W hW_ne
  have hs_max_wit : finite_walk_witness u s_max t := by
    simp [W] at hs_max_mem; exact hs_max_mem
  have hs_max_le : ∀ s, finite_walk_witness u s t → s ≤ s_max := by
    intro s hs
    have hs_mem : s ∈ W := by simp [W, hs]
    exact Finset.le_max' W s hs_mem
  by_cases hcase : i.castSucc < s_max
  · obtain ⟨j, hj_sb, hj_lt, hj_u, hj_succ⟩ :=
      recaman_same_height_band_one_matching_downcrossing N u hu s_max t hs_max_wit
    refine ⟨j, ?_, ?_, hj_lt, ?_, ?_⟩
    · simp [finite_walk_down_steps]
      rw [hj_u, hj_succ]
    · have hj1 : i.val = i.castSucc.val := rfl
      have hj2 : i.castSucc.val < s_max.val := hcase
      have hj3 : s_max.val ≤ j.castSucc.val := hj_sb
      have hj4 : j.castSucc.val = j.val := rfl
      exact Fin.lt_def.2 (by omega)
    · have hu_t : u t.castSucc = u s_max + 1 := hs_max_wit.2.1
      rw [hj_u, hu_t]
      ring_nf
      norm_num
    · intro s hs
      exact le_trans (hs_max_le s hs) hj_sb
  · have hs_max_le_i : s_max ≤ i.castSucc := not_lt.mp hcase
    have hi_up : u i.succ = u i.castSucc + 1 := by
      simp [finite_walk_witnessed_up_steps] at hi
      exact hi.1
    have hsa_lt_sb : u t.castSucc < u i.succ := by
      rw [hq_t, hi_up, hq_i]
      linarith
    have hstarts : i.succ < t.castSucc := by
      have : i.val < t.val := hit
      have hval : i.succ.val = i.val + 1 := rfl
      have htval : t.castSucc.val = t.val := rfl
      by_contra! hge
      have heq : i.succ = t.castSucc := by
        ext; omega
      have : u i.succ = u t.castSucc := by rw [heq]
      omega
    obtain ⟨j, hj_sb, hj_sa, hj_u, hj_succ⟩ :=
      recaman_higher_earlier_window_downcrossing_helper N u hu i.succ t.castSucc hstarts hsa_lt_sb
    refine ⟨j, ?_, ?_, ?_, ?_, ?_⟩
    · simp [finite_walk_down_steps]
      rw [hj_u, hj_succ]
    · have h1 : i.val + 1 = i.succ.val := rfl
      have h2 : i.succ.val ≤ j.castSucc.val := hj_sb
      have h3 : j.castSucc.val = j.val := rfl
      exact Fin.lt_def.2 (by omega)
    · have h1 : j.val = j.castSucc.val := rfl
      have h2 : j.castSucc.val < t.castSucc.val := hj_sa
      have h3 : t.castSucc.val = t.val := rfl
      exact Fin.lt_def.2 (by omega)
    · rw [hj_u, hi_up, hq_i, hq_t]
      ring_nf
      norm_num
    · intro s hs
      have hs_le : s ≤ s_max := hs_max_le s hs
      have hs_le_i : s ≤ i.castSucc := le_trans hs_le hs_max_le_i
      have hi_succ : i.castSucc ≤ i.succ := by
        have : i.castSucc.val ≤ i.succ.val := by
          have : i.castSucc.val = i.val := rfl
          have : i.succ.val = i.val + 1 := rfl
          omega
        exact Fin.le_def.2 this
      exact le_trans (le_trans hs_le_i hi_succ) hj_sb

open Classical in
lemma recaman_same_height_band_one_matching_aux (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (q : ℤ) :
    ∀ (n : ℕ) (S : Finset (Fin N)),
      S.card = n →
      S ⊆ finite_walk_witnessed_up_steps u →
      (∀ t ∈ S, u t.castSucc = q) →
      ∃ f : Fin N → Fin N,
        Set.InjOn f (S : Set (Fin N)) ∧
        ∀ t ∈ S, f t ∈ finite_walk_down_steps u ∧ f t < t ∧
          |u (f t).castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
          ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ (f t).castSucc := by
  intro n
  induction' n with n ih
  · intro S hcard _ _
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    refine ⟨id, ?_, ?_⟩
    · intro a ha
      simp at ha
    · intro t ht
      simp at ht
  · intro S hcard hS hheight
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let t := S.max' hS_ne
    have ht_mem : t ∈ S := Finset.max'_mem S hS_ne
    let S0 := S.erase t
    have hS0_card : S0.card = n := by
      rw [Finset.card_erase_of_mem ht_mem, hcard]
      rfl
    have hS0_sub : S0 ⊆ S := Finset.erase_subset t S
    have hS0_wit : S0 ⊆ finite_walk_witnessed_up_steps u := hS0_sub.trans hS
    have hS0_height : ∀ x ∈ S0, u x.castSucc = q := fun x hx => hheight x (hS0_sub hx)
    obtain ⟨f0, hf0_inj, hf0_prop⟩ := ih S0 hS0_card hS0_wit hS0_height
    by_cases hS0_ne : S0.Nonempty
    · let i := S0.max' hS0_ne
      have hi_mem_S0 : i ∈ S0 := Finset.max'_mem S0 hS0_ne
      have hi_mem_S : i ∈ S := hS0_sub hi_mem_S0
      have hi_ne_t : i ≠ t := Finset.ne_of_mem_erase hi_mem_S0
      have hi_le_t : i ≤ t := Finset.le_max' S i hi_mem_S
      have hi_lt_t : i < t := lt_of_le_of_ne hi_le_t hi_ne_t
      have hq_i : u i.castSucc = q := hheight i hi_mem_S
      have hq_t : u t.castSucc = q := hheight t ht_mem
      have hi_wit : i ∈ finite_walk_witnessed_up_steps u := hS hi_mem_S
      have ht_wit : t ∈ finite_walk_witnessed_up_steps u := hS ht_mem
      obtain ⟨j, hj_down, hj_gt_i, hj_lt_t, hj_band, hj_wit⟩ :=
        recaman_same_height_band_one_matching_exists_descent_between N u hu q i t hi_wit ht_wit hi_lt_t hq_i hq_t
      let f : Fin N → Fin N := fun x => if x = t then j else f0 x
      refine ⟨f, ?_, ?_⟩
      · intro a ha b hb heq
        simp only [Finset.mem_coe] at ha hb
        dsimp [f] at heq
        split_ifs at heq with ha_t hb_t hb_t
        · exact ha_t.trans hb_t.symm
        · exfalso
          have hb_S0 : b ∈ S0 := Finset.mem_erase.mpr ⟨hb_t, hb⟩
          have hf0_b := (hf0_prop b hb_S0).2.1
          have hb_le_i : b ≤ i := Finset.le_max' S0 b hb_S0
          have : (f0 b).val < j.val := by
            have h1 : (f0 b).val < b.val := hf0_b
            have h2 : b.val ≤ i.val := hb_le_i
            have h3 : i.val < j.val := hj_gt_i
            omega
          have : (f0 b).val = j.val := congrArg Fin.val heq.symm
          omega
        · exfalso
          have ha_S0 : a ∈ S0 := Finset.mem_erase.mpr ⟨ha_t, ha⟩
          have hf0_a := (hf0_prop a ha_S0).2.1
          have ha_le_i : a ≤ i := Finset.le_max' S0 a ha_S0
          have : (f0 a).val < j.val := by
            have h1 : (f0 a).val < a.val := hf0_a
            have h2 : a.val ≤ i.val := ha_le_i
            have h3 : i.val < j.val := hj_gt_i
            omega
          have : (f0 a).val = j.val := congrArg Fin.val heq
          omega
        · have ha_S0 : a ∈ S0 := Finset.mem_erase.mpr ⟨ha_t, ha⟩
          have hb_S0 : b ∈ S0 := Finset.mem_erase.mpr ⟨hb_t, hb⟩
          exact hf0_inj ha_S0 hb_S0 heq
      · intro x hx
        dsimp [f]
        split_ifs with hx_t
        · subst hx_t
          exact ⟨hj_down, hj_lt_t, hj_band, hj_wit⟩
        · have hx_S0 : x ∈ S0 := Finset.mem_erase.mpr ⟨hx_t, hx⟩
          exact hf0_prop x hx_S0
    · obtain ⟨j, hj_down, hj_lt_t, hj_band, hj_wit⟩ :=
        recaman_same_height_band_one_matching_exists_descent N u hu t (hS ht_mem)
      let f : Fin N → Fin N := fun _ => j
      refine ⟨f, ?_, ?_⟩
      · intro a ha b hb _
        simp only [Finset.mem_coe] at ha hb
        have ha_eq_t : a = t := by
          by_contra! hne
          have : a ∈ S0 := Finset.mem_erase.mpr ⟨hne, ha⟩
          exact hS0_ne ⟨a, this⟩
        have hb_eq_t : b = t := by
          by_contra! hne
          have : b ∈ S0 := Finset.mem_erase.mpr ⟨hne, hb⟩
          exact hS0_ne ⟨b, this⟩
        rw [ha_eq_t, hb_eq_t]
      · intro x hx
        have hx_eq_t : x = t := by
          by_contra! hne
          have : x ∈ S0 := Finset.mem_erase.mpr ⟨hne, hx⟩
          exact hS0_ne ⟨x, this⟩
        subst hx_eq_t
        exact ⟨hj_down, hj_lt_t, hj_band, hj_wit⟩

theorem recaman_same_height_band_one_matching (N : ℕ) (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (q : ℤ) (S : Finset (Fin N))
    (hS : S ⊆ finite_walk_witnessed_up_steps u)
    (hheight : ∀ t ∈ S, u t.castSucc = q) :
    ∃ f : Fin N → Fin N,
      Set.InjOn f (S : Set (Fin N)) ∧
      ∀ t ∈ S, f t ∈ finite_walk_down_steps u ∧ f t < t ∧
        |u (f t).castSucc - u t.castSucc| ≤ (1 : ℤ) ∧
        ∀ s : Fin (N+1), finite_walk_witness u s t → s ≤ (f t).castSucc := recaman_same_height_band_one_matching_aux N u hu q S.card S rfl hS hheight

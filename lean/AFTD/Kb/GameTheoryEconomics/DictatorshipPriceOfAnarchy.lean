import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DictatorshipMechanism
import AFTD.Kb.GameTheoryEconomics.IsMetricVotingPne
import AFTD.Kb.GameTheoryEconomics.MetricSocialCost
import AFTD.Kb.GameTheoryEconomics.MetricOptSocialCost

/-!
# dictatorship_price_of_anarchy

Topic: social_choice   Node: 6ff54b190ae8

Provenance: formalization of a published result. Source: arXiv:2612.38211 Theorem 3.2

For the Dictatorship voting mechanism dictatorship_mechanism d on n > 0 voters and m > 0 candidates in any metric space S with candidate locations y : Fin m → S and voter locations x : Fin n → S, pure Nash equilibria exist and every pure Nash equilibrium s : Fin n → Fin m has social cost at most (2n - 1) * metric_opt_social_cost hm y x; and for every n > 0, dictator d, and real c < 2n - 1, there exists a metric space S, candidate locations y, voter locations x with positive optimal social cost, and a pure Nash equilibrium s whose social cost is strictly greater than c * metric_opt_social_cost hm y x.
-/

open Finset

lemma dictatorship_price_of_anarchy_sc_split {S : Type*} [MetricSpace S] {n : ℕ} (c : S) (x : Fin n → S) (d : Fin n) :
    (∑ i, dist c (x i)) = dist c (x d) + ∑ i ∈ univ.erase d, dist c (x i) := by
  rw [← add_sum_erase univ _ (mem_univ d)]

lemma dictatorship_price_of_anarchy_dist_cd_star {S : Type*} [MetricSpace S] (cd c_star : S) (xd : S)
    (h : dist cd xd ≤ dist c_star xd) :
    dist cd c_star ≤ 2 * dist c_star xd := by
  have h1 : dist cd c_star ≤ dist cd xd + dist xd c_star := dist_triangle cd xd c_star
  rw [dist_comm xd c_star] at h1
  linarith

lemma dictatorship_price_of_anarchy_sum_dist_triangle {S : Type*} [MetricSpace S] {n : ℕ} (hn : 0 < n)
    (cd c_star : S) (x : Fin n → S) (d : Fin n) :
    ∑ i ∈ univ.erase d, dist cd (x i) ≤
      (∑ i ∈ univ.erase d, dist c_star (x i)) + ((n : ℝ) - 1) * dist cd c_star := by
  have h_le : ∀ i ∈ univ.erase d, dist cd (x i) ≤ dist c_star (x i) + dist cd c_star := by
    intro i _
    have := dist_triangle cd c_star (x i)
    linarith [dist_comm (x i) c_star]
  have h_sum := sum_le_sum h_le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h_sum
  have hcard : ((univ.erase d : Finset (Fin n)).card : ℝ) = ((n : ℝ) - 1) := by
    rw [card_erase_of_mem (mem_univ d), card_fin]
    have := Nat.cast_sub (R := ℝ) hn
    push_cast at this ⊢
    exact this
  rwa [hcard] at h_sum

lemma dictatorship_price_of_anarchy_nlin_helper (n : ℝ) (A B C : ℝ) (hn : 0 ≤ n - 1)
    (h1 : A ≤ B + (n - 1) * (2 * C))
    (h2 : C ≤ B) :
    A ≤ (2 * n - 1) * B := by
  have h3 : 2 * C ≤ 2 * B := by linarith
  have h4 : (n - 1) * (2 * C) ≤ (n - 1) * (2 * B) := mul_le_mul_of_nonneg_left h3 hn
  linarith

def dictatorship_price_of_anarchy_ex_y : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2

def dictatorship_price_of_anarchy_ex_x {n : ℕ} (d : Fin n) (i : Fin n) : ℝ :=
  if i = d then 1 else 0

lemma dictatorship_price_of_anarchy_ex_cost_zero {n : ℕ} (d : Fin n) :
    metric_social_cost dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) ⟨0, by decide⟩ = 1 := by
  dsimp [metric_social_cost, dictatorship_price_of_anarchy_ex_y, dictatorship_price_of_anarchy_ex_x]
  rw [sum_eq_single d]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact False.elim (h (mem_univ d))

lemma dictatorship_price_of_anarchy_ex_cost_one {n : ℕ} (hn : 0 < n) (d : Fin n) :
    metric_social_cost dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) 1 = 2 * (n : ℝ) - 1 := by
  dsimp [metric_social_cost, dictatorship_price_of_anarchy_ex_y, dictatorship_price_of_anarchy_ex_x]
  rw [← add_sum_erase univ (fun i => dist 2 (if i = d then 1 else 0)) (mem_univ d)]
  simp only [if_true]
  have hdist : dist (2 : ℝ) 1 = 1 := by rw [Real.dist_eq]; norm_num
  rw [hdist]
  have hrest : ∑ i ∈ univ.erase d, dist (2 : ℝ) (if i = d then (1 : ℝ) else 0) =
      ∑ i ∈ univ.erase d, (2 : ℝ) := by
    apply sum_congr rfl
    intro i hi
    have : i ≠ d := mem_erase.mp hi |>.1
    simp [this]
  rw [hrest, sum_const, nsmul_eq_mul]
  have hcard : (univ.erase d : Finset (Fin n)).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ d), card_fin]
  rw [hcard]
  have hn1 : 1 ≤ n := hn
  rw [Nat.cast_sub hn1]
  push_cast
  ring

lemma dictatorship_price_of_anarchy_ex_opt_cost {n : ℕ} (hn : 0 < n) (d : Fin n) :
    metric_opt_social_cost (by decide : 0 < 2) dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) = 1 := by
  dsimp [metric_opt_social_cost]
  apply le_antisymm
  · have h0 : (⟨0, by decide⟩ : Fin 2) ∈ (univ : Finset (Fin 2)) := mem_univ _
    have hmem : metric_social_cost dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) ⟨0, by decide⟩ ∈
        Finset.image (metric_social_cost dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d)) univ :=
      mem_image.mpr ⟨⟨0, by decide⟩, h0, rfl⟩
    have hle := Finset.min'_le _ _ hmem
    have hc0 := dictatorship_price_of_anarchy_ex_cost_zero d
    linarith
  · apply Finset.le_min'
    intro a ha
    rcases mem_image.mp ha with ⟨c, -, rfl⟩
    fin_cases c
    · rw [dictatorship_price_of_anarchy_ex_cost_zero]
    · change metric_social_cost dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) 1 ≥ 1
      rw [dictatorship_price_of_anarchy_ex_cost_one hn]
      have : (n : ℝ) ≥ 1 := by exact_mod_cast hn
      linarith

lemma dictatorship_price_of_anarchy_ex_is_pne {n : ℕ} (d : Fin n) :
    is_metric_voting_pne (dictatorship_mechanism d) dictatorship_price_of_anarchy_ex_y (dictatorship_price_of_anarchy_ex_x d) (fun _ => 1) := by
  intro i c
  dsimp [dictatorship_mechanism]
  by_cases hi : i = d
  · subst hi
    rw [Function.update_self]
    fin_cases c
    · dsimp [dictatorship_price_of_anarchy_ex_y, dictatorship_price_of_anarchy_ex_x]
      rw [Real.dist_eq, Real.dist_eq]
      norm_num
    · exact le_rfl
  · rw [Function.update_of_ne (Ne.symm hi)]

/-- Theorem 3.2: the Price of Anarchy of the Dictatorship voting mechanism on n voters is exactly 2n - 1. -/
theorem dictatorship_price_of_anarchy :
    (∀ (S : Type*) [MetricSpace S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : Fin n)
      (y : Fin m → S) (x : Fin n → S),
      (∃ s : Fin n → Fin m, is_metric_voting_pne (dictatorship_mechanism d) y x s) ∧
      (∀ s : Fin n → Fin m, is_metric_voting_pne (dictatorship_mechanism d) y x s →
        metric_social_cost y x (dictatorship_mechanism d s) ≤
          (2 * (n : ℝ) - 1) * metric_opt_social_cost hm y x)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (d : Fin n) (c : ℝ), c < 2 * (n : ℝ) - 1 →
      ∃ (S : Type) (_ : MetricSpace S) (m : ℕ) (hm : 0 < m)
        (y : Fin m → S) (x : Fin n → S) (s : Fin n → Fin m),
        0 < metric_opt_social_cost hm y x ∧
        is_metric_voting_pne (dictatorship_mechanism d) y x s ∧
        c * metric_opt_social_cost hm y x <
          metric_social_cost y x (dictatorship_mechanism d s)) := by
  constructor
  · intro S _ n m hn hm d y x
    constructor
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨c_min, -, hc_min⟩ := Finset.exists_min_image Finset.univ (fun c => dist (y c) (x d)) huniv
      use (fun _ => c_min)
      intro i c
      dsimp [dictatorship_mechanism]
      by_cases hi : i = d
      · subst hi
        rw [Function.update_self]
        exact hc_min c (Finset.mem_univ _)
      · rw [Function.update_of_ne (Ne.symm hi)]
    · intro s hs
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hmem := Finset.min'_mem
        (Finset.image (metric_social_cost y x) Finset.univ)
        (Finset.univ_nonempty.image (metric_social_cost y x))
      rcases Finset.mem_image.mp hmem with ⟨c_star, -, hc_star⟩
      have hpne : dist (y (s d)) (x d) ≤ dist (y c_star) (x d) := by
        have := hs d c_star
        dsimp [dictatorship_mechanism] at this
        rw [Function.update_self] at this
        exact this
      have htriangle := dictatorship_price_of_anarchy_dist_cd_star (y (s d)) (y c_star) (x d) hpne
      have hsplit_s := dictatorship_price_of_anarchy_sc_split (y (s d)) x d
      have hsplit_star := dictatorship_price_of_anarchy_sc_split (y c_star) x d
      have hsum_le := dictatorship_price_of_anarchy_sum_dist_triangle hn (y (s d)) (y c_star) x d
      have h_sc_le : ∑ i, dist (y (s d)) (x i) ≤
          ∑ i, dist (y c_star) (x i) + ((n : ℝ) - 1) * (2 * dist (y c_star) (x d)) := by
        calc ∑ i, dist (y (s d)) (x i)
          _ = dist (y (s d)) (x d) + ∑ i ∈ univ.erase d, dist (y (s d)) (x i) := hsplit_s
          _ ≤ dist (y c_star) (x d) + ((∑ i ∈ univ.erase d, dist (y c_star) (x i)) + ((n : ℝ) - 1) * dist (y (s d)) (y c_star)) := by linarith
          _ ≤ dist (y c_star) (x d) + ((∑ i ∈ univ.erase d, dist (y c_star) (x i)) + ((n : ℝ) - 1) * (2 * dist (y c_star) (x d))) := by
            have : 0 ≤ (n : ℝ) - 1 := by
              have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            nlinarith
          _ = (dist (y c_star) (x d) + ∑ i ∈ univ.erase d, dist (y c_star) (x i)) + ((n : ℝ) - 1) * (2 * dist (y c_star) (x d)) := by ring
          _ = ∑ i, dist (y c_star) (x i) + ((n : ℝ) - 1) * (2 * dist (y c_star) (x d)) := by rw [← hsplit_star]
      have h_xd_le_OPT : dist (y c_star) (x d) ≤ metric_social_cost y x c_star := by
        dsimp [metric_social_cost]
        exact single_le_sum (fun _ _ => dist_nonneg) (mem_univ d)
      have hn_pos : 0 ≤ (n : ℝ) - 1 := by
        have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h_main := dictatorship_price_of_anarchy_nlin_helper (n : ℝ) (∑ i, dist (y (s d)) (x i)) (metric_social_cost y x c_star)
        (dist (y c_star) (x d)) hn_pos (by exact h_sc_le) h_xd_le_OPT
      dsimp [dictatorship_mechanism, metric_social_cost]
      rw [hc_star] at h_main
      exact h_main
  · intro n hn d c hc
    refine ⟨ℝ, inferInstance, 2, by decide, dictatorship_price_of_anarchy_ex_y,
      dictatorship_price_of_anarchy_ex_x d, (fun _ => 1), ?_, ?_, ?_⟩
    · rw [dictatorship_price_of_anarchy_ex_opt_cost hn d]
      norm_num
    · exact dictatorship_price_of_anarchy_ex_is_pne d
    · rw [dictatorship_price_of_anarchy_ex_opt_cost hn d]
      dsimp [dictatorship_mechanism]
      rw [dictatorship_price_of_anarchy_ex_cost_one hn d]
      linarith

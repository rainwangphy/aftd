import AFTD.Prelude

/-!
# balanced_chain_clip_family

Topic: combinatorics   Node: b98080cb013e

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The probability law uses centered coefficients on a net of states at each scale.

Let g be real perturbations at finitely many positive integer scales s on n sites over a finite sample space. For positive δ and natural C assume the mean square at every site and scale is at most C s^16 (δ/(10^7 (C+1) s^11))². There is a set of at least half the samples and a total perturbation b bounded in absolute value by δ on all samples and sites. If two retained samples agree in g at every other scale, their change in b has magnitude bounded by the change in g at s and equals that change except on at most 2n/(10^9 s) sites.
-/

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_clip_threshold {s δ : ℝ} (sp : 1 ≤ s) (dp : 0 < δ) :
    0 ≤ δ * (1 / Real.sqrt s - 1 / Real.sqrt (s + 1)) ∧
    δ^2 ≤ 36 * s^3 * (δ * (1 / Real.sqrt s - 1 / Real.sqrt (s + 1)))^2 := by
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one sp
  let a := Real.sqrt s
  let b := Real.sqrt (s+1)
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  have asq : a^2 = s := Real.sq_sqrt hp.le
  have bsq : b^2 = s + 1 := Real.sq_sqrt (by positivity)
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ba : b ≤ 2*a := by nlinarith only [sp, asq, bsq, ap, bp]
  have hn : 0 ≤ δ * (1/a - 1/b) :=
    mul_nonneg dp.le (sub_nonneg.mpr (one_div_le_one_div_of_le ap ab))
  refine ⟨hn, ?_⟩
  have heq : (1/a - 1/b) * (a*b*(a+b)) = 1 := by
    field_simp
    nlinarith only [asq, bsq]
  have hl : δ ≤ δ * (1/a - 1/b) * (6*s*a) := by
    calc
      δ = δ * (1/a - 1/b) * (a*b*(a+b)) := by rw [mul_assoc, heq, mul_one]
      _ ≤ δ * (1/a - 1/b) * (a*(2*a)*(a+2*a)) := by gcongr
      _ = _ := by rw [← asq]; ring
  calc
    δ^2 ≤ (δ * (1/a - 1/b) * (6*s*a))^2 := pow_le_pow_left₀ dp.le hl 2
    _ = 36 * s^3 * (δ * (1/a - 1/b))^2 := by
      rw [mul_pow, mul_pow (6*s) a, asq]
      ring

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_clip_budget {s C M δ : ℝ} (sp : 1 ≤ s) (cp : 0 ≤ C)
    (mp : 0 ≤ M) (dp : 0 < δ) :
    1000000000 * s * (36 * s^3 * (M * (C * s^16) *
      (δ / (s^11 * (10000000 * (C+1))))^2)) ≤
      M/2 * (1/s - 1/(s+1)) * δ^2 := by
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one sp
  have hc : C / (C+1)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [cp, sq_nonneg C]
  have hs : 1/s^2 ≤ 2 * (1/s - 1/(s+1)) := by
    field_simp
    nlinarith only [sp, mul_nonneg hp.le (sub_nonneg.mpr sp)]
  calc
    _ = M * δ^2 * (36*1000000000 / 100000000000000) * (C / (C+1)^2) *
        (1/s^2) := by field_simp; ring
    _ ≤ M * δ^2 * (1/4) * 1 * (2 * (1/s - 1/(s+1))) := by
      have ct : (36*1000000000:ℝ) / 100000000000000 ≤ 1/4 := by norm_num
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left ct (by positivity)) hc (by positivity) (by positivity))
        hs (by positivity) (by positivity)
    _ = _ := by ring

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_clip_count {α : Type} [Fintype α] {s C δ : ℝ}
    (sp : 1 ≤ s) (cp : 0 ≤ C) (dp : 0 < δ) (g : α → ℝ)
    (variance : (∑ x, (g x)^2) ≤ (Fintype.card α : ℝ) * (C*s^16) *
      (δ / (s^11 * (10000000 * (C+1))))^2) :
    1000000000 * s *
      ((univ.filter (fun x => δ * (1 / Real.sqrt s - 1 / Real.sqrt (s+1)) < |g x|)).card : ℝ)
      ≤ (Fintype.card α : ℝ)/2 * (1/s - 1/(s+1)) := by
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one sp
  obtain ⟨hn, he⟩ := balanced_chain_clip_threshold sp dp
  let H := univ.filter (fun x => δ * (1 / Real.sqrt s - 1 / Real.sqrt (s+1)) < |g x|)
  have hH : (H.card : ℝ) * δ^2 ≤ 36 * s^3 * (∑ x, (g x)^2) := by
    calc
      _ = ∑ _x ∈ H, δ^2 := by simp
      _ ≤ ∑ x ∈ H, 36 * s^3 * (g x)^2 := by
        refine sum_le_sum fun x hx => he.trans ?_
        rw [← sq_abs (g x)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hn ((mem_filter.mp hx).2).le 2) (by positivity)
      _ ≤ ∑ x, 36 * s^3 * (g x)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = _ := by rw [mul_sum]
  apply (mul_le_mul_iff_left₀ (show 0 < δ^2 by positivity)).mp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hH.trans
    (mul_le_mul_of_nonneg_left variance (by positivity))) (by positivity)).trans
      (balanced_chain_clip_budget sp cp (by positivity) dp)

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_grid_majority {α : Type} [Fintype α] {n : ℕ} (np : 0 < n)
    (cost : α → ℕ) (low : 2 * (∑ x, cost x) ≤ Fintype.card α * n) :
    Fintype.card α ≤ 2 * (univ.filter (fun x => cost x ≤ n)).card := by
  let T := univ.filter (fun x => ¬ cost x ≤ n)
  have hT : T.card * n ≤ ∑ x, cost x := by
    calc
      _ = ∑ _x ∈ T, n := by simp
      _ ≤ ∑ x ∈ T, cost x := sum_le_sum fun _ hx => le_of_not_ge (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  have hcard : 2*T.card ≤ Fintype.card α := by
    apply (mul_le_mul_iff_left₀ np).mp
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hT).trans low
  have hpart : (univ.filter (fun x => cost x ≤ n)).card + T.card = Fintype.card α :=
    (card_filter_add_card_filter_not _).trans card_univ
  omega

open Finset in
set_option maxHeartbeats 1100000 in
theorem balanced_chain_grid_clipped {α : Type} [Fintype α] {n C N : ℕ}
    (np : 0 < n) {δ : ℝ} (dp : 0 < δ) (g : ℕ → α → Fin n → ℝ)
    (variance : ∀ s ∈ Ico 1 (N+1), ∀ i : Fin n,
      (∑ x, (g s x i)^2) ≤ (Fintype.card α : ℝ) * (C * (s : ℝ)^16) *
        (δ / ((s : ℝ)^11 * (10000000 * ((C : ℝ)+1))))^2) :
    ∃ E : Finset α, Fintype.card α ≤ 2*E.card ∧
      ∀ s ∈ Ico 1 (N+1), ∀ x ∈ E,
        1000000000*s * (univ.filter (fun i =>
          δ * (1 / Real.sqrt s - 1 / Real.sqrt ((s : ℝ)+1)) < |g s x i|)).card ≤ n := by
  let cap (s : ℕ) := δ * (1 / Real.sqrt s - 1 / Real.sqrt ((s : ℝ)+1))
  let cost (x : α) (s : ℕ) := 1000000000*s *
    (univ.filter (fun i => cap s < |g s x i|)).card
  let M := (Fintype.card α : ℝ)
  let f (s : ℕ) := -(1/(s : ℝ))
  have charge (s : ℕ) (hs : s ∈ Ico 1 (N+1)) :
      ((∑ x, cost x s : ℕ) : ℝ) ≤ (n : ℝ) * (M/2) * (f (s+1) - f s) := by
    have sp : (1 : ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
    have swap : (∑ x, (univ.filter (fun i => cap s < |g s x i|)).card) =
        ∑ i, (univ.filter (fun x => cap s < |g s x i|)).card := by
      simp only [card_filter]
      rw [sum_comm]
    unfold cost
    rw [← mul_sum, swap, mul_sum]
    push_cast
    calc
      _ ≤ ∑ _i : Fin n, M/2 * (1/(s : ℝ) - 1/((s : ℝ)+1)) := by
        apply sum_le_sum
        intro i hi
        exact balanced_chain_clip_count sp (Nat.cast_nonneg C) dp
          (fun x => g s x i) (variance s hs i)
      _ = _ := by simp [f]; ring
  let total (x : α) := ∑ s ∈ Ico 1 (N+1), cost x s
  have low : 2 * (∑ x, total x) ≤ Fintype.card α * n := by
    have hsum : ((∑ x, total x : ℕ) : ℝ) ≤ (n : ℝ) * (M/2) := by
      unfold total
      rw [sum_comm, Nat.cast_sum]
      calc
        _ ≤ ∑ s ∈ Ico 1 (N+1), (n : ℝ) * (M/2) * (f (s+1) - f s) := sum_le_sum charge
        _ = (n : ℝ) * (M/2) * (f (N+1) - f 1) := by
          rw [← mul_sum, sum_Ico_sub f (by omega : 1 ≤ N+1)]
        _ ≤ (n : ℝ) * (M/2) := by
          have hdiff : f (N+1) - f 1 ≤ 1 := by
            have hf : f (N+1) ≤ 0 := neg_nonpos.mpr (by positivity)
            have h1 : f 1 = -1 := by simp [f]
            linarith only [hf,h1]
          exact mul_le_of_le_one_right (by unfold M; positivity) hdiff
    have hl : (2 : ℝ) * ↑(∑ x, total x) ≤ (Fintype.card α : ℝ) * n := by
      unfold M at hsum
      linarith only [hsum]
    exact_mod_cast hl
  refine ⟨univ.filter (fun x => total x ≤ n), balanced_chain_grid_majority np total low, ?_⟩
  intro s hs x hx
  exact (single_le_sum (f := cost x) (fun _ _ => Nat.zero_le _) hs).trans (mem_filter.mp hx).2

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_clip_family {α : Type} [Fintype α] {n C N : ℕ}
    (np : 0 < n) {δ : ℝ} (dp : 0 < δ) (g : ℕ → α → Fin n → ℝ)
    (variance : ∀ s ∈ Ico 1 (N+1), ∀ i : Fin n,
      (∑ x, (g s x i)^2) ≤ (Fintype.card α : ℝ) * (C * (s : ℝ)^16) *
        (δ / ((s : ℝ)^11 * (10000000 * ((C : ℝ)+1))))^2) :
    ∃ (E : Finset α) (b : α → Fin n → ℝ),
      Fintype.card α ≤ 2*E.card ∧ (∀ x i, |b x i| ≤ δ) ∧
      ∀ s ∈ Ico 1 (N+1), ∀ x ∈ E, ∀ y ∈ E,
        (∀ t ∈ Ico 1 (N+1), t ≠ s → ∀ i, g t x i = g t y i) →
        (∀ i, |b x i - b y i| ≤ |g s x i - g s y i|) ∧
        1000000000*s*(univ.filter (fun i => b x i - b y i ≠ g s x i - g s y i)).card ≤ 2*n := by
  obtain ⟨E,size,good⟩ := balanced_chain_grid_clipped (C := C) (N := N) np dp g variance
  let cap (s : ℕ) := δ * (1 / Real.sqrt s - 1 / Real.sqrt ((s : ℝ)+1))
  let clip (s : ℕ) (z : ℝ) := max (min z (cap s)) (-(cap s))
  let b (x : α) (i : Fin n) := ∑ s ∈ Ico 1 (N+1), clip s (g s x i)
  have hp (s : ℕ) (hs : s ∈ Ico 1 (N+1)) : 0 ≤ cap s :=
    (balanced_chain_clip_threshold (show (1 : ℝ) ≤ s by exact_mod_cast (mem_Ico.mp hs).1) dp).1
  refine ⟨E, b, size, ?_, ?_⟩
  · intro x i
    let f (s : ℕ) := -(δ / Real.sqrt s)
    have hc (s : ℕ) : cap s = f (s+1) - f s := by
      simp [cap, f]
      ring
    calc
      |b x i| ≤ ∑ s ∈ Ico 1 (N+1), |clip s (g s x i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Ico 1 (N+1), cap s := by
        refine sum_le_sum fun s hs => abs_le.mpr ⟨le_max_right _ _, ?_⟩
        exact max_le (min_le_right _ _) (neg_le_self (hp s hs))
      _ = f (N+1) - f 1 := by simp_rw [hc]; rw [sum_Ico_sub f (by omega)]
      _ ≤ δ := by
        have hnp : f (N+1) ≤ 0 := neg_nonpos.mpr (by positivity)
        have hone : f 1 = -δ := by simp [f]
        linarith only [hnp,hone]
  · intro s hs x hx y hy diff
    have sub (i : Fin n) : b x i - b y i = clip s (g s x i) - clip s (g s y i) := by
      unfold b
      rw [← sum_sub_distrib, sum_eq_single_of_mem s hs]
      intro t ht hne
      rw [diff t ht hne i, sub_self]
    constructor
    · intro i
      rw [sub]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      exact (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le le_rfl (by rw [sub_self,abs_zero]; exact abs_nonneg _))
    · let B (z : α) := univ.filter (fun i => cap s < |g s z i|)
      have fixed (z : α) (i : Fin n) (hi : i ∉ B z) : clip s (g s z i) = g s z i := by
        have hb := abs_le.mp (show |g s z i| ≤ cap s by simpa [B] using hi)
        exact (congrArg (fun c => max c (-(cap s))) (min_eq_left hb.2)).trans
          (max_eq_left hb.1)
      have inc : (univ.filter (fun i => b x i - b y i ≠ g s x i - g s y i)) ⊆ B x ∪ B y := by
        intro i hi
        by_contra hn
        obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hn)
        exact (mem_filter.mp hi).2 (by rw [sub, fixed x i h1, fixed y i h2])
      calc
        _ ≤ 1000000000*s*((B x).card + (B y).card) :=
          Nat.mul_le_mul_left _ ((card_le_card inc).trans (card_union_le _ _))
        _ ≤ 2*n := by rw [mul_add, two_mul]; exact Nat.add_le_add (good s hs x hx) (good s hs y hy)

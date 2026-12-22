import AFTD.Prelude

/-!
# condorcet_single_area_recurrence_limit

Topic: social_choice   Node: 4d859544d04d

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For any one real area function starting at zero, nondecreasing and 1-Lipschitz, with increasing translated increments and convex chords on nonnegative arguments, the normalized four-seat union recurrence with any finite width and height has activation area minus terminal four-column tail strictly below 12/25. This is a limitation of that sufficient criterion only.
-/

set_option maxHeartbeats 4000000

theorem condorcet_single_area_recurrence_limit
    (B : ℝ → ℝ) (h0 : B 0 = 0) (hm : Monotone B)
    (hl : ∀ x y, x ≤ y → B y ≤ B x + (y-x))
    (hc : ∀ x y t, 0 ≤ x → x ≤ y → 0 ≤ t → B (x+t) + B y ≤ B x + B (y+t))
    (chord : ∀ x y z, 0 ≤ x → x ≤ y → y ≤ z →
      (z-x)*B y ≤ (z-y)*B x + (y-x)*B z)
    (Y : ℕ → ℕ → ℝ) (L D : ℕ)
    (hbase : ∀ t, 0 < t → 1 ≤ Y 0 t)
    (hn : ∀ j, 0 ≤ Y j 0)
    (hlarge : ∀ j t, L < t → 1 ≤ Y j t)
    (hstep : ∀ j < D, ∀ t < L, 1 ≤ Y (j+1) (t+1) ∨
      Y (j+1) t + B (Y j 4) - B (max 0 (Y j 4 + Y (j+1) t - Y j (t+4))) ≤
      Y (j+1) (t+1)) :
    B 1 - Y D 4 < 12/25 := by
  have test (p : ℕ → ℝ) (hp : p 0 = 0) (p1 : ∀ t, p t ≤ 1)
      (inc : ∀ t, p t ≤ p (t+4))
      (arg : ∀ t, 0 ≤ p 4 + p t - p (t+4))
      (good : ∀ t, p (t+1) ≤ p t + B (p 4) - B (p 4 + p t - p (t+4))) :
      p 4 ≤ Y D 4 := by
    have all (j) (hj : j ≤ D) (t) : p t ≤ Y j t := by
      induction j generalizing t with
      | zero =>
        rcases Nat.eq_zero_or_pos t with rfl|ht
        · rw [hp]
          exact hn _
        exact (p1 _).trans (hbase t ht)
      | succ j ih =>
        have hj' : j < D := hj
        specialize ih hj'.le
        induction t with
        | zero => exact hp.le.trans (hn _)
        | succ t it =>
          by_cases lt : t < L
          · rcases hstep j hj' t lt with h|h
            · exact (p1 _).trans h
            refine (good t).trans (le_trans ?_ h)
            have ha := hc (p 4 + p t - p (t+4)) (p 4) (Y j 4 - p 4)
              (arg t) (by linarith [inc t]) (by linarith [ih 4])
            rw [show p 4 + (Y j 4 - p 4) = Y j 4 by ring,
              show p 4 + p t - p (t+4) + (Y j 4 - p 4) = Y j 4 + p t - p (t+4) by ring] at ha
            have hb : max 0 (Y j 4 + Y (j+1) t - Y j (t+4)) ≤
                Y j 4 + p t - p (t+4) + (Y (j+1) t - p t) := by
              apply max_le
              · linarith [arg t, ih 4]
              linarith [ih (t+4)]
            have hz := hl (Y j 4 + p t - p (t+4))
              (Y j 4 + p t - p (t+4) + (Y (j+1) t - p t)) (by linarith)
            linarith only [ha,hz,hm hb]
          exact (p1 _).trans (hlarge _ _ (by omega))
    exact all D le_rfl 4
  have yn : 0 ≤ Y D 4 := by
    simpa using test (fun _ => 0) rfl (by simp) (by simp) (by simp) (by simp)
  have unit := hl 0 1 (by norm_num)
  by_contra! bad
  by_cases big : 1/4 ≤ B (175/256)
  · let p (t : ℕ) : ℝ := 1 - (3/4:ℝ)^t
    have eq : p 4 = 175/256 := by norm_num [p]
    have pp (t : ℕ) : (0:ℝ) ≤ (3/4:ℝ)^t := by positivity
    have pu (t : ℕ) : (3/4:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := test p (by simp [p]) (fun t => sub_le_self _ (pp t))
    have alpha (t) : p 4+p t-p (t+4) = 175/256*(1-(3/4:ℝ)^t) := by
      unfold p
      rw [pow_add]
      ring
    rw [eq] at h
    have hh : (175/256:ℝ) ≤ Y D 4 := by
      apply h
      · intro t
        unfold p
        rw [pow_add]
        linarith [pp t]
      · intro t
        rw [← eq,alpha]
        linarith [pu t]
      intro t
      rw [← eq,alpha,eq]
      have a := chord 0 (175/256*(1-(3/4:ℝ)^t)) (175/256) (by norm_num)
        (by linarith [pu t]) (by linarith [pp t])
      rw [h0] at a
      unfold p
      rw [pow_succ]
      linarith only [a,mul_le_mul_of_nonneg_right big (pp t)]
    linarith
  push Not at big
  have b9 : 19/50 ≤ B (9/10) := by linarith [hl (9/10) 1 (by norm_num)]
  let p : ℕ → ℝ
    | 0 => 0
    | 1 => 19/50
    | 2 => 633/1000
    | 3 => 801/1000
    | n+4 => 1 - (1/10)*(2/3:ℝ)^n
  have tail (t : ℕ) : p (t+4) = 1 - (1/10)*(2/3:ℝ)^t := by simp [p]
  have eq : p 4 = 9/10 := by norm_num [p]
  have pp (t : ℕ) : (0:ℝ) ≤ (2/3:ℝ)^t := by positivity
  have pu (t : ℕ) : (2/3:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 (t : ℕ) : p t ≤ 1 := by
    match t with
    | 0 | 1 | 2 | 3 => norm_num [p]
    | n+4 => rw [tail]; linarith [pp n]
  have inc (t : ℕ) : p t ≤ p (t+4) := by
    match t with
    | 0 | 1 | 2 | 3 => norm_num [p]
    | n+4 => rw [tail (n+4),tail n,pow_add]; linarith [pp n]
  have arg (t : ℕ) : 0 ≤ p 4+p t-p (t+4) := by
    rw [eq]
    match t with
    | 0 | 1 | 2 | 3 => norm_num [p]
    | n+4 => rw [tail (n+4),tail n,pow_add]; linarith [pu n]
  suffices hfin : p 4 ≤ Y D 4 by
    rw [eq] at hfin
    linarith only [h0,unit,bad,hfin]
  apply test p rfl h1 inc arg
  intro t
  rw [eq]
  match t with
  | 0 => norm_num [p,h0]; linarith
  | 1 =>
    have h := chord 0 (26/75) (175/256) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p]
    linarith
  | 2 =>
    have h := chord 0 (5197/9000) (175/256) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p]
    linarith
  | 3 =>
    have h := chord (175/256) (19727/27000) (9/10) (by norm_num) (by norm_num) (by norm_num)
    norm_num [p]
    linarith
  | n+4 =>
    have up : p 4 + p (n+4) - p (n+4+4) ≤ 9/10 := by linarith [inc (n+4)]
    have h := chord 0 _ (9/10) le_rfl (arg (n+4)) up
    rw [h0,eq,tail (n+4),tail n,pow_add] at h
    rw [show n+4+1 = n+1+4 by omega,tail (n+1),tail (n+4),tail n,pow_succ,pow_add]
    linarith only [h,mul_le_mul_of_nonneg_right b9 (pp n),pp n]

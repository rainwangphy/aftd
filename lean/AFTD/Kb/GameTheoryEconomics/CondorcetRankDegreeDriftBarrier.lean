import AFTD.Prelude

/-!
# condorcet_rank_degree_drift_barrier

Topic: social_choice   Node: b581d29d0c15

Provenance: helper lemma. OP-4157, IN-2704. Limitation of a local clock drift argument for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/degree_drift.md. Computations 76895, 76898 and 76901.

For each nonincreasing real sequence c on the naturals with c(0)=1 and c(4) at least .48, at least one of four periodic degree sequences has the following property. The sequences are constant two, constant three, constant four, and one alternating with four starting at one. For every real M there exists a natural n such that for all real sequences w,z with z(0) at least 1 and w(0) at least .501 times z(0), if for each i<n of degree d one has z(i+1) at least d times w(i) and w(i+1) at least c(d) z(i+1) minus d times (c(d−1)−c(d)) times (z(i)−w(i)), then z(n) exceeds M.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace ClockDrift

def step (p q d w z u t : ℝ) : Prop :=
  d*w ≤ t ∧ q*t - d*(p-q)*(z-w) ≤ u

lemma transfer {p q d x y w z u t : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hzx : x*z ≤ w) (h : step p q d w z u t)
    (hy : y ≤ q) (hp : 0 ≤ p-y) (mark : p-q ≤ x*(p-y)) :
    d*x*z ≤ t ∧ y*t ≤ u := by
  have scale := mul_le_mul_of_nonneg_left hzx hd
  have hm := mul_le_mul_of_nonneg_right mark hz
  have H : (p-q)*z ≤ (p-y)*w := by
    apply hm.trans
    rw [mul_comm x,mul_assoc]
    exact mul_le_mul_of_nonneg_left hzx hp
  refine ⟨by linarith only [scale,h.1],?_⟩
  have hx := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hy)
  have H' := mul_le_mul_of_nonneg_left H hd
  linarith only [hx,H',h.2]

def degree (a b i : ℕ) := if i % 2 = 0 then a else b

def chain (c : ℕ → ℝ) (a b n : ℕ) (w z : ℕ → ℝ) : Prop :=
  1 ≤ z 0 ∧ 0.501 * z 0 ≤ w 0 ∧ ∀ i < n,
    let d := degree a b i
    step (c (d-1)) (c d) d (w i) (z i) (w (i+1)) (z (i+1))

def grows (c : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ M : ℝ, ∃ n : ℕ, ∀ w z, chain c a b n w z → M < z n

lemma criterion (c : ℕ → ℝ) (a b : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hi : x ≤ 0.501) (hy : 0 ≤ y)
    (base : 1 < (b:ℝ)*y*(a*x))
    (a1 : y ≤ c a) (a2 : y ≤ c (a-1))
    (b1 : x ≤ c b) (b2 : x ≤ c (b-1))
    (A : c (a-1)-c a ≤ x*(c (a-1)-y))
    (B : c (b-1)-c b ≤ y*(c (b-1)-x)) : grows c a b := by
  intro M
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt M base
  refine ⟨2*m,?_⟩
  intro w z h
  have bound (j : ℕ) (hj : j ≤ m) :
      ((b:ℝ)*y*(a*x))^j ≤ z (2*j) ∧ x*z (2*j) ≤ w (2*j) := by
    induction j with
    | zero =>
      simp only [pow_zero,mul_zero]
      exact ⟨h.1,(mul_le_mul_of_nonneg_right hi (zero_le_one.trans h.1)).trans h.2.1⟩
    | succ j ih =>
      obtain ⟨f,g⟩ := ih (by omega)
      have pos := lt_trans zero_lt_one base
      have hn := (pow_pos pos j).le.trans f
      have ha := h.2.2 (2*j) (by omega)
      have hb := h.2.2 (2*j+1) (by omega)
      simp only [degree, show 2*j%2=0 by omega,if_true] at ha
      simp only [degree, show (2*j+1)%2≠0 by omega,if_false] at hb
      obtain ⟨l₁,u₁⟩ := transfer (Nat.cast_nonneg a) hn g ha a1 (sub_nonneg.mpr a2) A
      obtain ⟨l₂,u₂⟩ := transfer (Nat.cast_nonneg b)
        ((mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hx) hn).trans l₁) u₁ hb
        b1 (sub_nonneg.mpr b2) B
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      refine ⟨?_,u₂⟩
      rw [pow_succ',mul_assoc _ ((a:ℝ)*x)]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left f (mul_nonneg (Nat.cast_nonneg _) hx)).trans l₁)
        (mul_nonneg (Nat.cast_nonneg _) hy)).trans l₂
  exact hm.trans_le (bound m le_rfl).1

lemma constant (c : ℕ → ℝ) (anti : Antitone c) (a : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hi : x ≤ 0.501) (base : 1 < (a:ℝ)*x*(a*x))
    (A : c (a-1)-c a ≤ x*(c (a-1)-x)) : grows c a a := by
  have up : c a ≤ c (a-1) := anti (Nat.sub_le a 1)
  have q : x ≤ c a := by
    by_contra! h
    have h1 := mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ 1-x by linarith)
    have hp : 0 < x := lt_of_le_of_ne hx (by
      rintro rfl
      norm_num at base)
    linarith [mul_pos hp (sub_pos.mpr h)]
  exact criterion c a a x x hx hi hx base q (q.trans up) q (q.trans up) A A

end ClockDrift

theorem condorcet_rank_degree_drift_barrier (c : ℕ → ℝ)
    (one : c 0 = 1) (anti : Antitone c) (four : 0.48 ≤ c 4) :
    ClockDrift.grows c 2 2 ∨ ClockDrift.grows c 3 3 ∨
    ClockDrift.grows c 4 4 ∨ ClockDrift.grows c 1 4 := by
  by_cases x : c 1 - c 2 ≤ 0.501 * (c 1 - 0.501)
  · exact .inl (ClockDrift.constant c anti 2 0.501 (by norm_num) le_rfl (by norm_num) x)
  right
  by_cases y : c 2 - c 3 ≤ 0.35 * (c 2 - 0.35)
  · exact .inl (ClockDrift.constant c anti 3 0.35 (by norm_num) (by norm_num) (by norm_num) y)
  right
  by_cases z : c 3 - c 4 ≤ 0.30 * (c 3 - 0.30)
  · exact .inl (ClockDrift.constant c anti 4 0.30 (by norm_num) (by norm_num) (by norm_num) z)
  right
  have h3 := anti (by decide : 3 ≤ 4)
  have h1 := anti (by decide : 0 ≤ 1)
  by_cases w : c 3 ≤ 0.57
  · apply ClockDrift.criterion c 1 4 0.42 0.60 <;> norm_num <;> linarith
  · apply ClockDrift.criterion c 1 4 0.42 0.70 <;> norm_num <;> linarith

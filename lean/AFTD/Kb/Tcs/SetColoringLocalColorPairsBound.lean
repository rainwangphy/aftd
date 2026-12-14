import AFTD.Prelude

/-!
# set_coloring_local_color_pairs_bound

Topic: combinatorics   Node: 1810fd6136d4

Provenance: helper lemma. arXiv:2612.08712 lines 316-328

For any natural numbers $Q, d, v, w$ satisfying $d \ge 1$, $1 \le v \le \min(Q, d + 1)$, and $2w \le v$, $\binom{v}{2} - w \le \beta(v - 1 - w)$, where $\beta = 1$ if $d = 1$ and $\beta = \min(Q, 2\lfloor(d+1)/2\rfloor)$ otherwise.
-/

private lemma set_coloring_local_color_pairs_bound_aux
    (v w β : ℕ) (hv : 1 ≤ v) (hw : 2 * w ≤ v)
    (hβ1 : v - 1 ≤ β) (hβ2 : Even v → v ≤ β) :
    v.choose 2 - w ≤ β * (v - 1 - w) := by
  let n := v - 1 - w
  have hv_eq : v = n + w + 1 := by dsimp [n]; omega
  have hchoose : 2 * (v.choose 2 - w) ≤ v * (v - 1) - 2 * w := by
    rw [Nat.choose_two_right]
    calc
      2 * (v * (v - 1) / 2 - w) = 2 * (v * (v - 1) / 2) - 2 * w := by
        rw [Nat.mul_sub_left_distrib]
      _ ≤ v * (v - 1) - 2 * w := by
        exact Nat.sub_le_sub_right (Nat.mul_div_le (v * (v - 1)) 2) (2 * w)
  have hpoly : v * (v - 1) - 2 * w ≤ 2 * (β * n) := by
    by_cases hn0 : n = 0
    · subst n
      have hwle1 : w ≤ 1 := by omega
      interval_cases w
      · have hv1 : v = 1 := by omega
        subst v
        norm_num
      · have hv2 : v = 2 := by omega
        subst v
        norm_num
    · have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hv_eq]
      have hsimp : n + w + 1 - 1 = n + w := by omega
      rw [hsimp]
      by_cases hwn : w ≤ n
      · have hβ : n + w ≤ β := by omega
        rw [Nat.sub_le_iff_le_add]
        have hmul : (n + w) * n ≤ β * n := Nat.mul_le_mul_right n hβ
        have hw' : w * (w - 1) ≤ n * (n - 1) :=
          Nat.mul_le_mul hwn (Nat.sub_le_sub_right hwn 1)
        nlinarith
      · have hw_eq : w = n + 1 := by omega
        have heven : Even v := by
          rw [hv_eq]
          exact ⟨n + 1, by omega⟩
        have hβ : n + w + 1 ≤ β := by
          have := hβ2 heven
          omega
        rw [Nat.sub_le_iff_le_add]
        have hmul : (n + w + 1) * n ≤ β * n := Nat.mul_le_mul_right n hβ
        nlinarith
  exact Nat.le_of_mul_le_mul_left (by
    calc
      2 * (v.choose 2 - w) ≤ v * (v - 1) - 2 * w := hchoose
      _ ≤ 2 * (β * n) := hpoly
      _ = 2 * (β * (v - 1 - w)) := by simp [n]) (by norm_num)

/-- Local inequality on pairs of edges carrying a common color on a 2k-set. -/
lemma set_coloring_local_color_pairs_bound (Q d v w : ℕ)
    (hd : 1 ≤ d) (hw : 2 * w ≤ v) (hv : 1 ≤ v) (hv_le : v ≤ min Q (d + 1)) :
    v.choose 2 - w ≤ (if d = 1 then 1 else min Q (2 * ((d + 1) / 2))) * (v - 1 - w) := by
  by_cases hd1 : d = 1
  · subst d
    have hv2 : v ≤ 2 := le_trans hv_le (min_le_right Q 2)
    interval_cases v
    · have hw0 : w = 0 := by omega
      subst w
      norm_num
    · have hwle : w ≤ 1 := by omega
      interval_cases w <;> norm_num
  · have hβ1 : v - 1 ≤ min Q (2 * ((d + 1) / 2)) := by
      apply le_min
      · have hQ : v ≤ Q := le_trans hv_le (min_le_left Q (d + 1))
        omega
      · have hv_d : v ≤ d + 1 := le_trans hv_le (min_le_right Q (d + 1))
        omega
    have hβ2 : Even v → v ≤ min Q (2 * ((d + 1) / 2)) := by
      intro he
      apply le_min
      · exact le_trans hv_le (min_le_left Q (d + 1))
      · rcases he with ⟨k, hk⟩
        have hv_d : v ≤ d + 1 := le_trans hv_le (min_le_right Q (d + 1))
        omega
    rw [if_neg hd1]
    exact set_coloring_local_color_pairs_bound_aux v w (min Q (2 * ((d + 1) / 2))) hv hw hβ1 hβ2

import AFTD.Prelude

/-!
# condorcet_rank_fold_oscillation

Topic: social_choice   Node: 0db7e95d3e68

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For positive b and C at least b, two natural inputs at distance at most C give outputs at distance strictly below C after the triangular cutoff at t and the capped growth s plus eight b minus floor of s over b.
-/

open Finset
set_option maxHeartbeats 2000000

theorem condorcet_rank_fold_oscillation
    (b P C m n t : ℕ) (hb : 0 < b) (hc : b ≤ C) (h : Nat.dist m n ≤ C) :
    let g := fun s : ℕ => min P (s + 8*b - s/b)
    let f := fun z : ℕ => g (min z (2*t-z))
    Nat.dist (f m) (f n) < C := by
  dsimp only
  have d : Nat.dist (min m (2*t-m)) (min n (2*t-n)) ≤ C := by
    unfold Nat.dist at *
    omega
  have key (x y : ℕ) (hx : x ≤ y + C) : x + 8*b - x/b < (y + 8*b - y/b) + C := by
    have ha : x/b ≤ x := Nat.div_le_self _ _
    have ha' : y/b ≤ y := Nat.div_le_self _ _
    by_cases hxy : x ≤ y
    · have dle : y/b ≤ x/b + (y-x) := by
        have up : y < (x/b + (y-x) + 1)*b := by
          have h1 := Nat.mod_add_div x b
          have h2 := Nat.mod_lt x hb
          have h3 : y-x ≤ (y-x)*b := Nat.le_mul_of_pos_right _ hb
          rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,mul_comm (x/b)]
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr up)
      omega
    have mono : y/b ≤ x/b := Nat.div_le_div_right (by omega)
    by_cases same : x = y+C
    · have e := Nat.div_le_div_right (show y+b ≤ x by omega) (c:=b)
      rw [Nat.add_div_right _ hb] at e
      omega
    omega
  have h1 := key (min m (2*t-m)) (min n (2*t-n)) (by unfold Nat.dist at d; omega)
  have h2 := key (min n (2*t-n)) (min m (2*t-m)) (by unfold Nat.dist at d; omega)
  unfold Nat.dist
  omega

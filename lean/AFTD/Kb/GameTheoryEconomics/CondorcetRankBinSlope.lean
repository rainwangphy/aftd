import AFTD.Prelude

/-!
# condorcet_rank_bin_slope

Topic: social_choice   Node: 4d4dd7235580

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

An integer activation quota from the mean slope of a nonempty block of a convex area is at most N. With downward rounding the total loss is at most Q times block length, disjoint earlier blocks have no greater quota, and paying this rate on the final z places costs at most N times their area.
-/

set_option maxHeartbeats 1800000

theorem condorcet_rank_bin_slope
    {Q N : ℕ} (hQ : 0 < Q) (B : ℕ → ℕ) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    (s b : ℕ) (hb : 0 < b) :
    let r := N * (B (s+b) - B s) / (Q*b)
    r ≤ N ∧
    N * B (s+b) ≤ N * B s + b * (Q*r) + Q*b ∧
    (∀ a c : ℕ, 0 < c → a+c ≤ s →
      N * (B (a+c) - B a) / (Q*c) ≤ r) ∧
    (∀ z ≤ b, z * (Q*r) + N * B (s+b-z) ≤ N * B (s+b)) := by
  have incr (i j t : ℕ) (hij : i ≤ j) : B (i+t)-B i ≤ B (j+t)-B j := by
    have := hc i j t hij
    omega
  have slope (a c y d : ℕ) (h : a+c ≤ y) :
      d * (B (a+c)-B a) ≤ c * (B (y+d)-B y) := by
    have piece (i : ℕ) (hi : y ≤ i) : B (a+c)-B a ≤ c * (B (i+1)-B i) := by
      have aux (l : ℕ) (hi : a+l ≤ i) : B (a+l)-B a ≤ l * (B (i+1)-B i) := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc]
          have := incr (a+l) i 1 (by omega)
          specialize ih (by omega)
          omega
      exact aux c (by omega)
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have e : B (y+d+1)-B y = B (y+d)-B y + (B (y+d+1)-B (y+d)) := by
        have h1 := hm (show y ≤ y+d by omega)
        have h2 := hm (show y+d ≤ y+d+1 by omega)
        omega
      rw [e,Nat.mul_add]
      exact Nat.add_le_add ih (piece _ (by omega))
  let r := N * (B (s+b) - B s) / (Q*b)
  have hqb : 0 < Q*b := Nat.mul_pos hQ hb
  have less : r * (Q*b) ≤ N * (B (s+b)-B s) := Nat.div_mul_le_self _ _
  have more := Nat.lt_mul_div_succ (N * (B (s+b)-B s)) hqb
  have hbs := Nat.mul_le_mul_left N (hm (show s ≤ s+b by omega))
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hqb
    refine less.trans (Nat.mul_le_mul_left _ ?_)
    have := hl s (s+b) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    omega
  · change N * (B (s+b)-B s) < (Q*b)*(r+1) at more
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one, show Q*b*r=b*(Q*r) by ring] at more
    change _ ≤ N * B s + b * (Q*r) + _
    omega
  · intro a c hc' ha
    let u := N * (B (a+c)-B a) / (Q*c)
    have part : u * (Q*c) ≤ N * (B (a+c)-B a) := Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le hqb).mpr
    change u * (Q*b) ≤ _
    apply Nat.le_of_mul_le_mul_left _ hc'
    calc
      _ = b * (u * (Q*c)) := by ring
      _ ≤ b * (N * (B (a+c)-B a)) := Nat.mul_le_mul_left _ part
      _ = N * (b * (B (a+c)-B a)) := by ring
      _ ≤ N * (c * (B (s+b)-B s)) := Nat.mul_le_mul_left _ (slope a c s b ha)
      _ = _ := by ring
  · intro z hz
    have h1 := slope s (b-z) (s+b-z) z (by omega)
    have he : s+(b-z) = s+b-z := by omega
    rw [he, Nat.sub_add_cancel (by omega : z ≤ s+b)] at h1
    have h2 : z*(B (s+b)-B s) ≤ b*(B (s+b)-B (s+b-z)) := by
      have eq : B (s+b)-B s = (B (s+b-z)-B s)+(B (s+b)-B (s+b-z)) := by
        have := hm (show s ≤ s+b-z by omega)
        have := hm (show s+b-z ≤ s+b by omega)
        omega
      rw [eq,Nat.mul_add]
      exact (Nat.add_le_add_right h1 _).trans_eq (by rw [← Nat.add_mul,Nat.sub_add_cancel hz])
    have h3 : z*(Q*r) ≤ N*(B (s+b)-B (s+b-z)) := by
      apply Nat.le_of_mul_le_mul_left _ hb
      calc
        _ = z*(r*(Q*b)) := by ring
        _ ≤ z*(N*(B (s+b)-B s)) := Nat.mul_le_mul_left _ less
        _ = N*(z*(B (s+b)-B s)) := by ring
        _ ≤ N*(b*(B (s+b)-B (s+b-z))) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    rw [Nat.mul_sub] at h3
    have := Nat.mul_le_mul_left N (hm (show s+b-z ≤ s+b by omega))
    change z*(Q*r) + _ ≤ _
    omega

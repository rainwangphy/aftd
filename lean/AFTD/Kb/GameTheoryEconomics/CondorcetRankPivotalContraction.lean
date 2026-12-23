import AFTD.Prelude

/-!
# condorcet_rank_pivotal_contraction

Topic: social_choice   Node: 285aa1bad4ad

Provenance: helper lemma. OP-4157, IN-2587. An adaptive alternative to the fixed fold for the four-seat election problem in https://hexagonmath.org/pdf/2611.00898v1. The shared-input obstruction and shifted rank model are described in state/campaigns/condorcet_four_tools/rank_transmission.md.

A sufficient weighted discrepancy estimate for shifted ranks. Give a disagreement with larger rank j weight (1+a)^j. The load z is at least one, is one through m and has upward increments at most a squared per bin. Copy from i to i+1 with probability 1/z i except at the top and use a common fallback at most m+1. If the mass of each pivotal pair is at most (1−3a) times the load at the larger rank times its input budget, the total upper bound on output discrepancies is at most 1−a times the weighted input budget.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 2500
namespace RankMotion

lemma steps {a : ℝ} (ha : 0 < a) (hs : a ≤ 1) {v j : ℕ} (h : v < j) :
    (a^2*((j:ℝ)-v))*(1+a)^(v+1) ≤ a*(1+a)^j := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have he : j=v+1+d := hd
  rw [he,pow_add (1+a) (v+1) d]
  have B := one_add_mul_le_pow (show -2 ≤ a by linarith) d
  push_cast
  have l : a*((v:ℝ)+1+d-v) ≤ (1+a)^d := by linarith
  calc
    _ = (a*(1+a)^(v+1)) * (a*((v:ℝ)+1+d-v)) := by ring
    _ ≤ (a*(1+a)^(v+1)) * (1+a)^d := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by ring

lemma row {a : ℝ} {n m : ℕ} {z : ℕ → ℝ}
    (ha : 0 < a) (hs : 3*a ≤ 1) (hm : m+1<n)
    (hz : ∀ i < n, 1 ≤ z i) (flat : ∀ i ≤ m, z i=1)
    (rise : ∀ i < n, ∀ j < n, i < j → z j - z i ≤ a^2*((j:ℝ)-i))
    {i j : ℕ} (ij : i<j) (jn : j<n) :
    let q := fun x => if x+1<n then 1 / z x else 0
    z j * (q j * (1+a)^(j+1) +
      max 0 (q i - q j) * (1+a)^(max i m+1)) ≤ (1+2*a)*(1+a)^j := by
  intro q
  have zi := hz i (ij.trans jn)
  have zj := hz j jn
  have pos : 0 < z j := lt_of_lt_of_le zero_lt_one zj
  have eq : q i = 1/z i := if_pos (by omega : i+1<n)
  have B : 1 ≤ 1+a := by linarith
  have W : 0 ≤ (1+a)^j := by positivity
  by_cases jm : j ≤ m
  · have eqq : q j = 1/z j := if_pos (by omega : j+1<n)
    rw [eq,eqq,flat i (le_trans ij.le jm),flat j jm,sub_self,max_self,zero_mul,
      add_zero,one_div,inv_one,one_mul,one_mul,pow_succ]
    linarith [mul_nonneg ha.le W]
  let v := max i m
  have vj : v<j := by unfold v; omega
  have vn := vj.trans jn
  have ev : z i=z v := by
    rcases le_total m i with H|H
    · exact congrArg z (max_eq_left H).symm
    · dsimp only [v]
      rw [max_eq_right H,flat _ H,flat _ le_rfl]
  have zv := hz v vn
  have l : z j*(1/z i) ≤ 1 + a^2*((j:ℝ)-v) := by
    rw [ev,mul_one_div,div_le_iff₀ (by linarith : 0<z v)]
    have h : 0 ≤ (j:ℝ)-v := by exact sub_nonneg.mpr (by exact_mod_cast vj.le)
    linarith [rise v vn j jn vj, mul_nonneg (mul_nonneg (sq_nonneg a) h) (sub_nonneg.mpr zv)]
  have c := steps ha (by linarith) vj
  have t : z j * (1/z j) = 1 := by field_simp
  have e : z j * q j ≤ 1 := by
    dsimp [q]
    split
    · exact t.le
    simp
  have p : 0 ≤ z j*q j := by
    dsimp [q]
    split <;> positivity
  have u : z j * max 0 (q i-q j) ≤ 1-z j*q j + a^2*((j:ℝ)-v) := by
    have h : 0 ≤ (j:ℝ)-v := by exact sub_nonneg.mpr (by exact_mod_cast vj.le)
    rw [mul_max_of_nonneg _ _ pos.le,mul_zero,mul_sub,eq]
    exact max_le (add_nonneg (sub_nonneg.mpr e) (mul_nonneg (sq_nonneg a) h)) (by linarith)
  have w : (1+a)^(v+1) ≤ (1+a)^(j+1) := pow_le_pow_right₀ B (by omega)
  change z j * (q j * (1+a)^(j+1) + max 0 (q i-q j)*(1+a)^(v+1)) ≤ _
  have r := mul_le_mul_of_nonneg_right u (show 0 ≤ (1+a)^(v+1) by positivity)
  have s := mul_le_mul_of_nonneg_left w (sub_nonneg.mpr e)
  have k : (1+a)^(j+1)=(1+a)^j*(1+a) := pow_succ _ _
  linarith only [r,s,c,k]
end RankMotion

theorem condorcet_rank_pivotal_contraction
    {S : Type} [Fintype S] (a : ℝ) (n m : ℕ) (z : ℕ → ℝ)
    (ha : 0 < a) (hs : 3*a ≤ 1) (hm : m+1<n)
    (hz : ∀ i < n, 1 ≤ z i) (flat : ∀ i ≤ m, z i=1)
    (rise : ∀ i < n, ∀ j < n, i<j → z j-z i ≤ a^2*((j:ℝ)-i))
    (i j : S → ℕ) (P B : S → ℝ)
    (ord : ∀ s, i s < j s ∧ j s < n)
    (mass : ∀ s, 0 ≤ P s ∧ 0 ≤ B s ∧ P s ≤ (1-3*a)*z (j s)*B s) :
    let q := fun x => if x+1<n then 1/z x else 0
    (∑ s, P s*(q (j s)*(1+a)^(j s+1) +
        max 0 (q (i s)-q (j s))*(1+a)^(max (i s) m+1))) ≤
      (1-a)*∑ s, B s*(1+a)^j s := by
  intro q
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  obtain ⟨l,k⟩ := ord s
  obtain ⟨_,b,u⟩ := mass s
  have t := RankMotion.row ha hs hm hz flat rise l k
  let C := q (j s)*(1+a)^(j s+1) + max 0 (q (i s)-q (j s))*(1+a)^(max (i s) m+1)
  change z (j s)*C ≤ _ at t
  have r : 0 ≤ q (j s) := by
    have w := hz (j s) k
    dsimp [q]
    split <;> positivity
  have h : 0 ≤ C := by
    unfold C
    positivity
  apply (mul_le_mul_of_nonneg_right u h).trans
  have a1 := mul_le_mul_of_nonneg_left t (mul_nonneg (show 0 ≤ 1-3*a by linarith) b)
  have a2 := mul_nonneg (sq_nonneg a) (mul_nonneg b (show 0 ≤ (1+a)^j s by positivity))
  linarith only [a1,a2]

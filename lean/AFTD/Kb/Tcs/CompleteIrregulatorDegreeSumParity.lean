import AFTD.Prelude

/-!
# complete_irregulator_degree_sum_parity

Topic: graphs   Node: 6784d78116ce

Provenance: helper lemma. Helper for the closed formula in OP-4228, arXiv:2612.33060, Section 9.

For natural h=t+D with t positive, the base sum 2 times binomial(h,3) plus (h−1)t has the same parity as tD.
-/

theorem complete_irregulator_degree_sum_parity (h t D : ℕ) (ht : 1 ≤ t) (hs : h = t + D) :
    (2 * h.choose 3 + (h - 1) * t) % 2 = t * D % 2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  have e : (h - 1) * (1 + r) = (1 + r) * D + r * (r + 1) := by
    rw [show h-1 = r + D by omega]
    ring
  have he : Even (r * (r + 1)) := by
    rcases Nat.even_or_odd r with h|h
    · exact h.mul_right _
    · exact Even.mul_left (show Even (r + 1) by simpa using h.add_one) _
  obtain ⟨k,hk⟩ := he
  omega

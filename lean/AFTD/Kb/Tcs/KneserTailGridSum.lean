import AFTD.Prelude

/-!
# kneser_tail_grid_sum

Topic: combinatorics   Node: 7eac3822cf3b

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

If a ≤ b and b divides M whenever b is positive, the sum of b over t less than M with (t+1)b ≤ Ma is Ma.
-/

open Finset in
theorem kneser_tail_grid_sum {M a b : ℕ} (h : a ≤ b)
    (hd : 0 < b → b ∣ M) :
    (∑ t ∈ range M, if (t+1)*b ≤ M*a then b else 0) = M*a := by
  by_cases hb : b = 0
  · have ha : a = 0 := by omega
    simp [ha,hb]
  obtain ⟨c,hc⟩ := hd (by omega)
  have le : c*a ≤ M := by rw [hc,mul_comm b]; exact Nat.mul_le_mul_left c h
  have eq : M*a = c*a*b := by rw [hc]; ring
  have hf : (range M).filter (fun t => (t+1)*b ≤ M*a) = range (c*a) := by
    ext t
    rw [mem_filter,mem_range,mem_range,eq]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h.2 (by omega),
      fun h => ⟨h.trans_le le,Nat.mul_le_mul_right _ h⟩⟩
  rw [← sum_filter,hf,sum_const,card_range,smul_eq_mul,eq]

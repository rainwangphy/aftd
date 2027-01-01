import AFTD.Prelude

/-!
# odd_prime_prefix_contraction

Topic: graphs   Node: a7a624c36b52

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Fix a natural N and a map a on naturals. Suppose for every n ≥ N there is a permutation e of Fin n such that for every i and every prime r with r² < 2n dividing 2i+1, a(r) divides e(i)+1. Then a(r) ≤ r for each prime r > 2.
-/

theorem odd_prime_prefix_contraction (N : ℕ) (a : ℕ → ℕ)
    (h : ∀ n : ℕ, N ≤ n → ∃ e : Equiv.Perm (Fin n),
      ∀ i : Fin n, ∀ r : ℕ, r.Prime → r*r < 2*n → r ∣ 2*i.val+1 → a r ∣ (e i).val+1)
    (r : ℕ) (hr : r.Prime) (ho : 2 < r) : a r ≤ r := by
  by_contra! hbad
  let L := N+r
  have hL : 0 < L := by unfold L; omega
  have hn : N ≤ L*r := le_trans (by unfold L; omega : N ≤ L)
    (Nat.le_mul_of_pos_right L hr.pos)
  obtain ⟨e,he⟩ := h (L*r) hn
  have small : r*r < 2*(L*r) := by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by unfold L; omega) hr.pos
  have pick (i : Fin L) : ∃ t : Fin (L*r), 2*t.val+1 = (2*i.val+1)*r := by
    obtain ⟨x,hx⟩ := (show Odd (2*i.val+1) from ⟨i.val,rfl⟩).mul (hr.odd_of_ne_two (by omega))
    have hlt := Nat.mul_lt_mul_of_pos_right (show 2*i.val+1 < 2*L by omega) hr.pos
    rw [hx,mul_assoc] at hlt
    exact ⟨⟨x,by omega⟩,hx.symm⟩
  choose t ht using pick
  have val (i : Fin L) : ∃ z : Fin ((L*r)/(a r)), (e (t i)).val+1 = a r*(z.val+1) := by
    obtain ⟨c,hc⟩ := he (t i) r hr small (by rw [ht]; exact dvd_mul_left _ _)
    have cp : 0 < c := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0,mul_zero] at hc
      omega)
    have cb : c ≤ L*r / a r := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < a r)).mpr
      rw [mul_comm,← hc]
      exact (e (t i)).isLt
    exact ⟨⟨c-1,by omega⟩,by change (e (t i)).val+1 = a r*(c-1+1); rwa [Nat.sub_add_cancel cp]⟩
  choose z hz using val
  have hi : Function.Injective z := by
    intro i j hij
    have ht' : t i = t j := by
      apply e.injective
      apply Fin.ext
      suffices heq : (e (t i)).val+1 = (e (t j)).val+1 from Nat.add_right_cancel heq
      rw [hz i,hz j,hij]
    have h' := ht i
    rw [ht',ht j] at h'
    have he' := Nat.mul_right_cancel hr.pos h'
    exact Fin.ext (by omega)
  have hc : L ≤ L*r/a r := by simpa using Fintype.card_le_of_injective z hi
  exact (Nat.mul_lt_mul_of_pos_left hbad hL).not_ge
    ((Nat.le_div_iff_mul_le (show 0 < a r by omega)).mp hc)

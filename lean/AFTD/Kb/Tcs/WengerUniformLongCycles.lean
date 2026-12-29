import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerPrimeDimensionOneLong
import AFTD.Kb.Tcs.WengerPrimeLongCycles
import AFTD.Kb.Tcs.WengerPrimeBoundaryLongCycles
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.WengerExtensionRowCycles
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wenger_uniform_long_cycles

Topic: graphs   Node: c9617e9d25d6

Provenance: original. Related work: OP-4398, arXiv:2612.38329, Conjecture 1 and Theorems 1.1 and 1.2. Uniform complement to the short interval for prime powers of characteristic at least seven.

For any type F in any universe with instances Field F and Fintype F, any explicit natural number p, an instance CharP F p, and an explicit hypothesis hp that p is prime, assume hp7 that 7 ≤ p. For any natural numbers n and k, assume the four separate hypotheses hn that 1 ≤ n, hsize that n+1 ≤ Fintype.card F, hk that (2*Fintype.card F+1)*(Fintype.card F)^(n-1) < k, and hu that k ≤ (Fintype.card F)^(n+1). Then there exist a vertex a in the sum of two copies of (Fin (n+1) → F) and a walk w from a to a in wengerGraph n F such that w.IsCycle and w.length = 2*k.
-/

theorem wenger_uniform_long_cycles (F : Type*) [Field F] [Fintype F] (p : ℕ)
    [CharP F p] (hp : p.Prime) (hp7 : 7 ≤ p)
    (n k : ℕ) (hn : 1 ≤ n) (hsize : n+1 ≤ Fintype.card F)
    (hk : (2*Fintype.card F+1)*Fintype.card F^(n-1) < k) (hu : k ≤ Fintype.card F^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  by_cases prime : Fintype.card F=p
  · rw [prime] at hsize hk hu
    by_cases base : n=1
    · subst n
      rw [Nat.sub_self,pow_zero,mul_one] at hk
      exact wenger_prime_dimension_one_long F p hp prime k (by omega) hk hu
    by_cases bd : n+1=p
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [Nat.succ_sub_one] at hk
      rw [bd] at hu
      exact wenger_prime_boundary_long_cycles F p hp prime hp7 d k bd hk hu
    have lo : p^2 < k := by
      have h := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ n-1 by omega)
      rw [pow_one] at h
      rw [sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) h) hk
    exact wenger_prime_long_cycles F p hp prime n k (by omega) (by omega) lo hu
  have hq : p^2 ≤ Fintype.card F := by
    have : Fact p.Prime := ⟨hp⟩
    let := ZMod.algebra F p
    have eq : Fintype.card F=p^Module.finrank (ZMod p) F := by
      rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
    rw [eq] at prime hsize ⊢
    apply Nat.pow_le_pow_right (by omega)
    by_contra! h
    interval_cases Module.finrank (ZMod p) F
    · rw [pow_zero] at hsize
      omega
    · exact prime (pow_one _)
  by_cases large : p ≤ n+1
  · exact wenger_extension_long_cycles F p hp hp7 hq n k large hsize hk hu
  have bound : (1+2*(p-1))*p < k := by
    have c : 1 ≤ Fintype.card F^(n-1) := Nat.one_le_pow _ _ (by omega)
    have a := Nat.mul_le_mul_right p (by omega : 1+2*(p-1) ≤ 2*p)
    have b := Nat.le_mul_of_pos_right (2*Fintype.card F+1) c
    nlinarith
  exact wenger_extension_row_cycles F p hp (by omega) hq n k hn (by omega) bound hu

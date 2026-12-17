import AFTD.Prelude
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_short_prime_cost

Topic: graphs   Node: dc46c55c48e6

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

Among polynomials of degree below s the number of divisors of E strictly increases on multiplying by a new factor p of natural degree below s. Use Finset.card_lt_card on the strict inclusion with witness p, LUCount.mem_small and Polynomial.degree_le_natDegree.
-/

open Polynomial Finset LUCount Classical in
theorem lu_short_prime_cost {F : Type} [Field F] [Finite F] {E p : F[X]} {s : ℕ}
    (hp : p.natDegree < s) (fresh : ¬ p ∣ E) :
    ((small F s).filter fun v => v ∣ E).card <
    ((small F s).filter fun v => v ∣ E*p).card := by
  have hp_small : p ∈ small F s := by
    rw [mem_small]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree (p := p)) (by exact_mod_cast hp)
  have hsub : (small F s).filter (fun v => v ∣ E) ⊆
      (small F s).filter (fun v => v ∣ E * p) := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_filter]
    exact ⟨hv.1, dvd_mul_of_dvd_left hv.2 p⟩
  have hp_mem : p ∈ (small F s).filter (fun v => v ∣ E * p) := by
    rw [mem_filter]
    exact ⟨hp_small, dvd_mul_left p E⟩
  have hp_notmem : p ∉ (small F s).filter (fun v => v ∣ E) := by
    intro h
    exact fresh (mem_filter.mp h).2
  have hssub : (small F s).filter (fun v => v ∣ E) ⊂
      (small F s).filter (fun v => v ∣ E * p) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro h
    apply hp_notmem
    rw [h]
    exact hp_mem
  exact card_lt_card hssub

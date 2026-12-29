import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerSingleStrip
import AFTD.Kb.Tcs.WengerTranslateAssembly
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence
import AFTD.Kb.Tcs.WengerTwoTerminalTranslates

/-!
# wenger_prime_dimension_one_long

Topic: graphs   Node: b73b26955228

Provenance: formalization of a published result. Source: OP-4398, arXiv:2612.38329, Section 1 before Conjecture 1, citing [19] for the case n=1. Here the upper interval is derived via one adjustable strip.

For any type F in any universe with instances Field F and Fintype F, any explicit natural number p, an instance CharP F p, an explicit hypothesis hp that p is prime, and a separate hypothesis hf that Fintype.card F = p, take any natural number k. Under the three separate hypotheses hp3 that 3 ≤ p, hk that 2*p+1 < k and hu that k ≤ p^2, there exist a vertex x in the sum of two copies of (Fin (1+1) → F) and a walk w from x to x in wengerGraph 1 F such that w.IsCycle and w.length = 2*k.
-/

open WGEmbed WGMap WGCyc in
theorem wenger_prime_dimension_one_long (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F=p)
    (k : ℕ) (hp3 : 3 ≤ p) (hk : 2*p+1 < k) (hu : k ≤ p^2) :
    ∃ (x : (Fin (1+1) → F) ⊕ (Fin (1+1) → F)) (w : (wengerGraph 1 F).Walk x x),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  have full : p^2 = (p-1)*p+p := by
    rw [← Nat.succ_mul,show (p-1).succ=p by omega,sq]
  have bound : (p-1)*p = (p-1)*(p-1)+(p-1) := by
    rw [← Nat.mul_succ,show (p-1).succ=p by omega]
  obtain ⟨l,run,eq⟩ :=
    wenger_single_strip hp3 (hp.odd_of_ne_two (by omega)) (p^2-k) (by omega)
  have len : 2*p+l = 2*k := by omega
  let b : Row 1 F := 0
  let y := b - moment (0 : F)
  have hy : y ∈ pack b := WGMap.mem b 0
  have he : pack b ∩ {y} = {y} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hy)
  obtain ⟨good,ports⟩ := base_cycle hf y
  obtain ⟨w,hw,_⟩ := leaf_cycle (by decide : 1 ≤ 1) hp3 hf he
    (Finset.mem_singleton_self y) good ports run
  rw [len] at hw
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F := F) p 1 hp3
  obtain ⟨j,hj,hj'⟩ := wenger_row_embedding P hP
  refine ⟨j (w 0),simple_graph_cycle_of_injective_sequence _ (j ∘ w) (2*k) ?_ ?_ ?_ ?_⟩
  · omega
  · intro i hi
    rcases (hw.2.2 i hi).2 with ha | ha
    · exact hj' _ _ ha
    · exact (hj' _ _ ha).symm
  · exact congrArg j hw.1
  · intro i hi z hz h
    exact hw.2.1 hi hz (hj h)

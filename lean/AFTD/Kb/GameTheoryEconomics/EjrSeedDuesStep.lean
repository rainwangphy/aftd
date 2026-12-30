import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesIncrement
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_dues_step

Topic: social_choice   Node: ab345233d5af

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

If a still-unwitnessed demand falls short of a fee and its seed mass is at least (t−1)/t², one more purchase of it adds at least (t−1)t times the purchase cost to the combined balance and seed potential.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_step {n a t : ℕ} {S D U G : Finset (Fin n)} {M : Blocks n}
    (ht : 4 ≤ t) (sub : G ⊆ S)
    (hg : (t+1)*n ≤ G.card*(t*a)) (se : (t-1)*n ≤ t^2*(G ∩ D).card*a)
    (mix : ∀ i ∈ S, jr D i + jr U i ≤ 1)
    (low : ∀ i ∈ G, initial D M i ≤ t)
    (cheap : (∑ i ∈ G, fee t (jr D i) (jr U i) (initial D M i))*a < t*n) :
    (∑ i ∈ S, cash t (jr D i) (jr U i) (initial D M i))*a + (t-1)*t*n ≤
        (∑ i ∈ S, cash t (jr D i) (jr U i) (initial D (G::M) i))*a := by
  let B := fun (L : Blocks n) i => cash t (jr D i) (jr U i) (initial D L i)
  have eq (i : Fin n) : initial D (G::M) i = initial D M i + jr G i := by
    by_cases g : i ∈ G <;> simp [initial,more,jr,g] <;> omega
  have inc (i) (ig : i ∈ G) :
      B M i + t*(t-1)^2 + t^2*jr D i ≤
        B (G::M) i + (t-1)^2*fee t (jr D i) (jr U i) (initial D M i) := by
    unfold B
    rw [eq,show jr G i=1 by simp [jr,ig]]
    exact ejr_seed_dues_increment ht (mix i (sub ig)) (low i ig)
  have z := sum_le_sum inc
  have inter : ∑ i ∈ G, jr D i = (G ∩ D).card := by
    unfold jr
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
  simp only [sum_add_distrib,← mul_sum,inter,sum_const,smul_eq_mul] at z
  have gain : (∑ i ∈ G, B M i)*a+(t-1)*t*n ≤ (∑ i ∈ G, B (G::M) i)*a := by
    have id : (t-1)^2+(t-1) = (t-1)*t := by
      nlinarith only [congrArg (fun j => (t-1)*j) (show t-1+1=t by omega)]
    linarith only [Nat.mul_le_mul_right a z, Nat.mul_le_mul_left ((t-1)^2) hg, se,
      Nat.mul_le_mul_left ((t-1)^2) cheap.le,congrArg (fun j => j*n) id]
  have other : (∑ i ∈ S \ G, B M i) = ∑ i ∈ S \ G, B (G::M) i := by
    apply sum_congr rfl
    intro i hi
    unfold B
    rw [eq,show jr G i=0 by simp [jr,(mem_sdiff.mp hi).2],add_zero]
  change (∑ i ∈ S, B M i)*a+_ ≤ (∑ i ∈ S, B (G::M) i)*a
  rw [← sum_sdiff sub,← sum_sdiff sub,other]
  linarith only [gain]

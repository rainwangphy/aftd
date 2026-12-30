import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_prepaid_of_gain

Topic: social_choice   Node: 019ef93ee422

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

A family paying for all prepaid purchases with truncated hit counts net of seeds and with a final witness on every demand admits scale one and zero prices.
-/

open Finset EJRPrepaid EJRBoost

theorem ejr_prepaid_of_gain {n a t z : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t) (ds : D ⊆ S) (sol : surplus S D F a t z) :
    ∃ P L r, scheme S D F P a t 1 L (fun _ => 0) r := by
  obtain ⟨P,L,p,af,hl,ins,sat,cost⟩ := sol
  refine ⟨P,L,fun i => 1+jr D i + net D P L t i,one_pos,p,af,hl,ins,?_,?_,?_⟩
  · intro i si
    have eq : jr (rest S D P) i = jr (rest univ D P) i := by simp [jr,rest,si]
    simp only [net,eq,one_mul,zero_mul,add_zero]
    by_cases d : i ∈ D
    · have hv : 2 ≤ initial D L i := by simp [initial,bonus,d]
      have zero : jr (rest univ D P) i = 0 := by simp [jr,rest,d]
      rw [zero,show jr D i = 1 by simp [jr,d]]
      omega
    · rw [show jr D i = 0 by simp [jr,d]]
      unfold jr
      split <;> omega
  · simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sumJ ds,one_mul]
    rw [mul_comm n,mul_comm a (∑ i ∈ S, net D P L t i)] at cost
    rw [add_mul,add_mul,add_mul]
    omega
  · intro G g small
    obtain ⟨i,ig,done⟩ := sat G g
    have := small i ig
    omega

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDiscount
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_charge

Topic: social_choice   Node: ecd46a1f8a35

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Use the unscaled balance 1+b+v−w, with subtraction truncated at zero, and sum the charges before applying the price test.

For positive t, K use the same demand and list hypotheses as ejr_prepaid_discount. Write b for the seed indicator, u for ordinary eligibility and v for the number of list incidences at a voter. On U require 2b+v+u+K at most t+1. Outside U require b+w at least one and b+v+u at most t+w for a nonnegative integral charge w. The mass integral of v must pay both the list length and the integral of w. If every unwitnessed demand has mass at most K/t in U, then a scheme exists.
-/

open EJRDiscount EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1300000

theorem ejr_prepaid_charge {n a t K : ℕ} {S D U : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {w : Fin n → ℕ}
    (tp : 0<t) (kp : 0<K) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (pf : P ⊆ F) (af : afford S D a P) (ins : inside F M) (uses : ∀ G ∈ P, G ∈ M)
    (bounds : ∀ i ∈ S, let u := jr (rest S D P) i
                        if i ∈ U then initial D M i + u + K ≤ t+1
                        else 1 ≤ jr D i + w i ∧ jr D i + deg M i + u ≤ t + w i)
    (sum : M.length*n+(∑ i ∈ S, w i)*a ≤ (∑ i ∈ S, deg M i)*a)
    (fees : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → t*(G ∩ U).card*a≤K*n) :
    possible S D F a t := by
  let r := fun i => 1+jr D i+deg M i-w i
  refine ⟨_,_,_,_,_,ejr_prepaid_discount (r:=r) tp kp h pf af ins uses ?_ ?_ fees⟩
  · intro i si
    have b := bounds i si
    have e : initial D M i = 2*jr D i+deg M i := by
      by_cases d : i ∈ D <;> simp [initial,bonus,jr,d]
    have y : jr (rest S D P) i ≤ 1 := by unfold jr; split <;> omega
    simp only [r,e] at b ⊢
    split_ifs at b ⊢ <;> omega
  have up : (∑ i ∈ S, (1+jr D i+deg M i)) ≤ (∑ i ∈ S, r i)+(∑ i ∈ S, w i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => by dsimp [r]; omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sumJ ds] at up
  linarith only [sum,Nat.mul_le_mul_right a up]

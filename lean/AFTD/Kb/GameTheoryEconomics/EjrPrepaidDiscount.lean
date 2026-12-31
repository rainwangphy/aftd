import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# ejr_prepaid_discount

Topic: social_choice   Node: 3bf8be148eb1

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Discount the price by one unit on voters with at least K remaining slots. This permits paying the full lower-endpoint balance on that set.

Consider the price problem of ejr_prepaid_adaptive with positive t, K and demand mass at least 1+1/t. Given valid promotions and purchases, let h count their hits including two initial hits per seed, and u indicate an eligible fresh voter. Assume integer balances cover the required sum at unit scale. On U require h+u+K at most t+1 and balance at most 1+h. Elsewhere require balance at most h and at most 1+t−u. Every demand without a witness must have mass at most K/t in U. Then the balances multiplied by K and prices K−1 on U and K elsewhere satisfy the scheme.
-/

namespace EJRDiscount
open EJRPrepaid EJRStrip EJRThree Finset
set_option maxHeartbeats 1300000

lemma count {n K : ℕ} (k : 0<K) (G U : Finset (Fin n)) :
    (∑ i ∈ G, price K U i) + (G ∩ U).card = G.card*K := by
  have eq : G.filter (fun i => i ∈ U) = G ∩ U := by ext; simp
  have v : (∑ i ∈ G, if i ∈ U then (1:ℕ) else 0) = (G ∩ U).card := by
    rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
  rw [← v,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ G, K := sum_congr rfl (fun i _ => by unfold price; split_ifs <;> omega)
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma pay {n a t K : ℕ} (tp : 0<t) (kp : 0<K) {G U : Finset (Fin n)}
    (size : (t+1)*n ≤ G.card*(t*a))
    (discount : t*(G ∩ U).card*a ≤ K*n) :
    K*n ≤ (∑ i ∈ G, price K U i)*a := by
  apply Nat.le_of_mul_le_mul_left _ tp
  linarith only [Nat.mul_le_mul_left K size,discount,
    congrArg (fun b => t*b*a) (count kp G U)]

lemma endpoints {K t h u r : ℕ} (kp : 0<K) (low : h+u+K≤t+1) (qr : r≤1+h) :
    K*r+(K-1)*(t+1-h-u)+K*u≤K*(1+t) := by
  let d := t+1-h-u
  have z : d+h+u=t+1 := by unfold d; omega
  have e : K≤d := by unfold d; omega
  change K*r+(K-1)*d+K*u≤_
  linarith only [congrArg (K * ·) z,congrArg (· * d) (Nat.sub_add_cancel kp),e,
    Nat.mul_le_mul_left K qr]

end EJRDiscount
open EJRDiscount EJRPrepaid EJRStrip EJRThree Finset

theorem ejr_prepaid_discount {n a t K : ℕ} {S D U : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {r : Fin n → ℕ}
    (tp : 0<t) (kp : 0<K)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (pf : P ⊆ F) (af : afford S D a P) (ins : inside F M) (uses : ∀ G ∈ P, G ∈ M)
    (bounds : ∀ i ∈ S, let b := initial D M i
                        let u := jr (rest S D P) i
                        if i ∈ U then b+u+K≤t+1 ∧ r i≤1+b else r i≤b ∧ r i+u≤1+t)
    (sum : M.length*n+(D.card+S.card)*a ≤ (∑ i ∈ S, r i)*a)
    (fees : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → t*(G ∩ U).card*a≤K*n) :
    scheme S D F P a t K M (price K U) (fun i => K*r i) := by
  refine ⟨kp,pf,af,ins,uses,?_,?_,fun G g m =>
    EJRDiscount.pay tp kp (h G g).2 (fees G g m)⟩
  · intro i hi
    have b := bounds i hi
    simp only at b ⊢
    unfold price
    split
    next y =>
      rw [if_pos y] at b
      exact ⟨by omega,Nat.mul_le_mul_left _ b.2,endpoints kp b.1 b.2⟩
    next y =>
      rw [if_neg y] at b
      refine ⟨le_rfl,Nat.mul_le_mul_left _ (by omega),?_⟩
      rw [← mul_add,← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
  · rw [← mul_sum,mul_assoc]
    exact Nat.mul_le_mul_left _ sum

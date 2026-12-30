import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedSmallIncome
import AFTD.Kb.GameTheoryEconomics.EjrSeedFillLocal
import AFTD.Kb.GameTheoryEconomics.EjrSeedFullPrices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_filling

Topic: social_choice   Node: cddd3a3accbc

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

Suppose each claim has at most one fresh quota, all purchases are within capacity, and every claim without a witness has its entire fresh trace at t purchases. Then the seed alternative holds for each allowed threshold w.
-/

open EJRPrepaid EJRThree EJRFork Finset

theorem ejr_seed_filling {n t a w : ℕ} {D S : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {L : Blocks n}
    (ht : 4 ≤ t) (pos : 0 < w) (bd : t*w ≤ n) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (small : ∀ G ∈ F, (G \ D).card*a ≤ n)
    (ins : inside F L) (cap : ∀ i ∈ S, deg L i + jr D i ≤ t)
    (full : ∀ G ∈ F, (∀ i ∈ G, initial D L i ≤ t) → ∀ i ∈ G, i ∉ D → deg L i = t) :
    choice S D F a t w := by
  let m := (spare D L t).card*a
  let k := max m w
  let d := if w ≤ m then w else 0
  have sp : m ≤ k := le_max_left _ _
  have wk : w ≤ k := le_max_right _ _
  have dw : d ≤ w := by unfold d; split <;> omega
  have dk := dw.trans wk
  have kv : 0 < t*k := Nat.mul_pos (by omega) (pos.trans_le wk)
  have eq : d*m = k*d := by
    unfold d k
    split
    next e => rw [max_eq_left e,mul_comm]
    next => simp
  have good : t*k*(L.length*n+(D.card+S.card)*a+d) ≤
      (∑ i ∈ S, storeBal D L t k d i)*a := by
    have inc : t*L.length*n ≤ (∑ i ∈ S, income D L t i)*a :=
      ejr_seed_small_income ht h small ins
    have sub : spare D L t ⊆ S := (filter_subset _ _).trans ds
    simp only [storeBal,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sumJ ds,sumJ sub,mul_one]
    unfold m at eq
    linarith only [Nat.mul_le_mul_left k inc,congrArg (t * ·) eq]
  have create (u v z : ℕ) (su : u ≤ t*d) (ss : 0 < z → m < z) :
      account S D F a t u v z := by
    refine ⟨∅,t*k,L,fees D L t k d,storeBal D L t k d,kv,empty_subset _,
      by simp [afford,rest],ins,by simp,fun i hi => ejr_seed_fill_local ht dk i hi (cap i hi),?_,?_,ss⟩
    · linarith only [Nat.mul_le_mul_left t good,Nat.mul_le_mul_left (t*k) su,Nat.zero_le (t*k*v)]
    exact fun G g miss => ejr_seed_full_prices ht ((Nat.mul_le_mul_left t dw).trans bd)
      dk sp (h G g).2 (full G g miss)
  by_cases le : w ≤ m
  · exact Or.inl (create _ _ _ (by simp [d,le]) (by omega))
  exact Or.inr (create _ _ _ (Nat.zero_le _) (by omega))

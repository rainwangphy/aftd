import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs

/-!
# ejr_seed_small_income

Topic: social_choice   Node: 2b63c7410770

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

Below a fresh quota per demand, price one on seed hits and (t−1)/t on fresh hits pays for every list inside the family.
-/

open Finset EJRThree

theorem ejr_seed_small_income {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {L : Blocks n} (ht : 4 ≤ t)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (small : ∀ G ∈ F, (G \ D).card*a ≤ n) (ins : inside F L) :
    t*L.length*n ≤ (∑ i ∈ S, (if i ∈ D then t else t-1)*deg L i)*a := by
  have fees := EJRThree.funded (U := univ \ D) ht h ins (by
    intro G g
    have eq : G ∩ (univ \ D) = G \ D := by ext i; simp
    rw [eq]
    exact small G (ins G g))
  have eq : EJRThree.price t (univ \ D) = fun i => if i ∈ D then t else t-1 := by
    funext i
    by_cases hi : i ∈ D <;> simp [EJRThree.price,hi]
  rw [eq] at fees
  exact fees

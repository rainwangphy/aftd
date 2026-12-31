import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchObstruction
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_prepaid_near_quota

Topic: social_choice   Node: d63472efe92c

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Every active demand must have a seed by the total mass lower bound. Apply the multiple-prefix obstruction. This covers arbitrary auxiliary demands already paying at baseline prices, including the variant grid.

Take n voters, seed set D inside S and integral t≥4. Measure mass as a times the number of voters and charge n per purchase. Demands in F lie in S and have mass at least (t+1)n/t. An active demand pays less than n at price one on seeds and (t−1)/t elsewhere. For positive n a prepaid scheme exists if every active demand has fresh mass at most n+n/(100000 t²). No restriction on overlaps or on the fresh mass of demands already paying at least n.
-/

open EJRBatch Finset EJRPrepaid EJRStrip

theorem ejr_prepaid_near_quota {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (small : ∀ G ∈ F, (t-1)*G.card*a+(D ∩ G).card*a < t*n →
      100000*t*t*((G \ D).card*a-n) ≤ n) :
    possible S D F a t := by
  by_contra bad
  have seeds (G : Finset (Fin n)) (g : G ∈ F) (u : active D a t G) :
      (D ∩ G).Nonempty := by
    have z := small G g u
    by_contra! no
    have e : G \ D = G := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (by
      rw [inter_comm];exact no))
    rw [e] at z
    have v : n ≤ t*(G.card*a-n) := by
      have p : G.card*a ≤ (G.card*a-n)+n := by omega
      linarith only [(h G g).2,Nat.mul_le_mul_left t p]
    linarith only [v,z,hn,Nat.mul_le_mul_right (t*(G.card*a-n)) ht]
  obtain ⟨G,g,ac,w⟩ := (ejr_batch_obstruction ht ds h seeds bad).2
  exact w.not_ge (small G g ac)

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDisjointLarge
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_prepaid_large_intersect

Topic: social_choice   Node: 45f8d020bbc6

Provenance: helper lemma. OP-22, IN-3649. Prepaid purchases for the two-size approach to arXiv:2007.01795, Section 7.1, Question 2. Reuses the incidence and endpoint lemmas of ejr_prepaid_adaptive and the earlier reduction via removal of voters. Experiment 95548 tested overlapping outside claims and the effect of buying a whole mark. Use baseline prices if all demands are small. Otherwise a minimum-seed large demand would have to miss another large demand in any failure.

Use voter mass a/n, seeds D, voters S, integral t at least four and demands in F contained in S of mass at least 1+1/t. Call a demand large if its mass outside D exceeds one. If the large demands are pairwise intersecting, a prepaid price scheme exists. There are no restrictions on the smaller demands.
-/

open EJRStrip EJRPrepaid Finset
set_option maxHeartbeats 800000

theorem ejr_prepaid_large_intersect {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (meet : ∀ H ∈ F, n < (H \ D).card*a → ∀ G ∈ F, n < (G \ D).card*a →
      ¬Disjoint G H) :
    ∃ P K M c r, EJRPrepaid.scheme S D F P a t K M c r := by
  classical
  by_contra fail
  let B := F.filter (fun G => n < (G \ D).card*a)
  have pos : B.Nonempty := by
    by_contra absent
    apply fail
    refine EJRStrip.base ht ds h (fun G g => le_of_not_gt ?_)
    exact fun gt => absent ⟨G,mem_filter.mpr ⟨g,gt⟩⟩
  obtain ⟨H,hb,least⟩ := exists_min_image B (fun G => (G ∩ D).card) pos
  obtain ⟨f,big⟩ := mem_filter.mp hb
  obtain ⟨G,g,dis,y⟩ := ejr_prepaid_disjoint_large ht ds h f big.le
    (fun J j l _ _ => least J (mem_filter.mpr ⟨j,l⟩)) fail
  exact meet H f big G g y dis

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSeedCover
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSparseFresh
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_prepaid_seed_threshold

Topic: social_choice   Node: e00f7d72c5b7

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

Suppose the mass of each claim is at least 1+1/t and t is integral and at least four. With a fresh quota and at least (t−1)/t² of seeds in each claim a prepaid scheme exists, with no bound on degrees, intersections or matching number.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_prepaid_seed_threshold {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (big : ∀ G ∈ F, n ≤ (G \ D).card*a)
    (se : ∀ G ∈ F, (t-1)*n ≤ t^2*(G ∩ D).card*a) :
    ∃ P K L c r, scheme S D F P a t K L c r := by
  obtain ⟨B,ins,af,inc,tr⟩ := EJRRepair.chooseMarks hn
    (fun G g => ⟨(h G g).1,big G g⟩)
  exact ⟨_,ejr_prepaid_seed_cover ht ds h ins (fun G g => big G (ins G g)) af inc tr
    (fun G g _ => se G g)⟩

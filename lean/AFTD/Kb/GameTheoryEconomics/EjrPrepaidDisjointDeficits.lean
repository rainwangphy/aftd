import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidLargeIntersect
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip

/-!
# ejr_prepaid_disjoint_deficits

Topic: social_choice   Node: 75b3b86761d5

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Apply the exchange argument on the failing restriction of ejr_prepaid_reduction. Every large demand there fails the test for a full purchase even before counting any spare seeds. Lift two disjoint ones back to the original family.

For t at least four and positive n, give the n voters mass a/n each. Suppose D is a set of seeds in S, and the demands in F are subsets of S of mass at least 1+1/t. If no prepaid scheme exists then there are two disjoint demands each having more than a fresh quota and t times its mass strictly less than t+1 plus its seed mass.
-/

namespace EJRExchange
open EJRStrip Finset

def short {n : ℕ} (D : Finset (Fin n)) (a t : ℕ) (H : Finset (Fin n)) : Prop :=
  n < (H \ D).card*a ∧ t*H.card*a < (t+1)*n+(D ∩ H).card*a

end EJRExchange
open EJRExchange EJRStrip Finset
set_option maxHeartbeats 1000000

theorem ejr_prepaid_disjoint_deficits {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (fail : ¬possible S D F a t) :
    ∃ H ∈ F, ∃ J ∈ F, short D a t H ∧ short D a t J ∧ Disjoint J H := by
  classical
  obtain ⟨V,E,L,_,eq,lf,ev,sub,hard,no⟩ := EJRStrip.minimum hn ht ds h fail
  have poor (H) (f : H ∈ L) (l : n < (H \ E).card*a) : short D a t H := by
    have b : (H \ E) = (H \ D) := by
      ext i
      rw [eq]
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun m => ⟨m.1,fun d => m.2 ⟨d,(sub H f).1 m.1⟩⟩,fun m =>
        ⟨m.1,fun w => m.2 w.1⟩⟩
    have e : E ∩ H = D ∩ H := by
      rw [eq,inter_assoc,inter_eq_right.mpr (sub H f).1]
    have y := hard.2.2 H f l.le
    rw [e] at y
    rw [b] at l
    exact ⟨l,lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_add_right _ _)) y⟩
  by_contra! nope
  apply no
  refine ejr_prepaid_large_intersect ht ev sub ?_
  intro H f x J j y
  exact nope H (lf f) J (lf j) (poor H f x) (poor J j y)

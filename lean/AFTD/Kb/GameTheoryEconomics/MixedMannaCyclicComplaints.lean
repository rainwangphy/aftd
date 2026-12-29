import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_cyclic_complaints

Topic: fair_division   Node: 83ae31d4f850

Provenance: helper lemma. IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

For every finite set of m items and every three real additive valuations of the items, with arbitrary signs, write V(A,i,j) for i's value of j's bundle in an assignment A and U(A,i) for V(A,i,i). A failure from i to j means strict envy even allowing deletion of at most one item in total from the two bundles. There are three distinct agents i,j,k and complete Pareto efficient assignments A,B,C, possibly equal, such that each EF1 failure in A is i toward j, each in B is j toward k, and each in C is k toward i.
-/

namespace MannaCycleLink
open MixedManna MannaSplit
variable {m : ℕ} {v : Fin 3 → Fin m → ℝ}

def arrow (v : Fin 3 → Fin m → ℝ) (i j : Fin 3) : Prop :=
  ∃ A : Fin m → Fin 3, efficient v A ∧ ∀ u w, fails v A u w → u=i ∧ w=j

lemma orient (v : Fin 3 → Fin m → ℝ) (i j k : Fin 3)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    (arrow v i j ∧ arrow v k i) ∨ (arrow v i k ∧ arrow v j i) := by
  obtain ⟨a,b,A,B,ia,ab,bi,p,q,_,f,g,_⟩ := mixed_manna_complaint_path m v i
  have h : (a=j ∧ b=k) ∨ (a=k ∧ b=j) := by
    have : ∀ i j k a b : Fin 3, i ≠ j → j ≠ k → k ≠ i → i ≠ a → a ≠ b → b ≠ i →
        (a=j ∧ b=k) ∨ (a=k ∧ b=j) := by decide
    exact this i j k a b ij jk ki ia ab bi
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨⟨A,p,f⟩,⟨B,q,g⟩⟩
  · exact Or.inr ⟨⟨A,p,f⟩,⟨B,q,g⟩⟩

lemma triangle (v : Fin 3 → Fin m → ℝ) :
    (arrow v 0 1 ∧ arrow v 1 2 ∧ arrow v 2 0) ∨
    (arrow v 0 2 ∧ arrow v 2 1 ∧ arrow v 1 0) := by
  have h0 := orient v 0 1 2 (by decide) (by decide) (by decide)
  have h1 := orient v 1 2 0 (by decide) (by decide) (by decide)
  have h2 := orient v 2 0 1 (by decide) (by decide) (by decide)
  tauto
end MannaCycleLink

theorem mixed_manna_cyclic_complaints (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    ∃ (i j k : Fin 3) (A B C : Fin m → Fin 3), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      MixedManna.efficient v A ∧ MixedManna.efficient v B ∧ MixedManna.efficient v C ∧
      (∀ x y, MannaSplit.fails v A x y → x=i ∧ y=j) ∧
      (∀ x y, MannaSplit.fails v B x y → x=j ∧ y=k) ∧
      (∀ x y, MannaSplit.fails v C x y → x=k ∧ y=i) := by
  rcases MannaCycleLink.triangle v with
    ⟨⟨A,p,a⟩,⟨B,q,b⟩,⟨C,r,c⟩⟩|⟨⟨A,p,a⟩,⟨B,q,b⟩,⟨C,r,c⟩⟩
  · exact ⟨0,1,2,A,B,C,by decide,by decide,by decide,p,q,r,a,b,c⟩
  · exact ⟨0,2,1,A,B,C,by decide,by decide,by decide,p,q,r,a,b,c⟩

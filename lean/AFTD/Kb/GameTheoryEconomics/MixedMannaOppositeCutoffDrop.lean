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
# mixed_manna_opposite_cutoff_drop

Topic: fair_division   Node: 2043f6ce71a4

Provenance: helper lemma. IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

For common weak signs, suppose that i fails toward j at A and j toward i at B, with k the remaining agent and U_k(A) at most U_k(B). Every k toward j failure at U_i at least U_i(A) has U_k strictly less than U_k(A). Require the analogous k toward i condition at B. For the strict endpoints E of A and F of B in the sense of mixed_manna_qualified_endpoint, suppose that k fails toward i at E and toward j at F. If every partition has a bundle worth at least t to i, then t ≤ U_i(F) < U_i(A), U_j(B) < U_j(E), and U_k(E) < U_k(F). Some assignment W failing k toward i has U_j(W) > U_j(B) and U_k(A) ≤ U_k(W) < min(U_k(B), U_k(F)).
-/

open MannaBoundary MannaSplit MannaGuarantee MannaSweep MixedManna

theorem mixed_manna_opposite_cutoff_drop (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (t : ℝ) (h : covers v i t)
    (A B E F : Fin m → Fin 3)
    (f : fails v A i j) (g : fails v B j i)
    (a : clears v i k j (own v i A) A) (b : clears v j k i (own v j B) B)
    (ab : own v k A ≤ own v k B)
    (e : endpoint v i j k A E) (d : endpoint v j i k B F)
    (fe : fails v E k i) (fd : fails v F k j) :
    t ≤ own v i F ∧ own v i F < own v i A ∧ own v j B < own v j E ∧
      own v k E < own v k F ∧
      ∃ W, fails v W k i ∧ own v j B < own v j W ∧
        own v k A ≤ own v k W ∧ own v k W < own v k B ∧ own v k W < own v k F := by
  obtain ⟨C,ci,cj,ck⟩ := MannaCycle.crossing v hs i j k ij jk ki A B f g
  rw [min_eq_left ab] at ck
  have ej : own v j B < own v j E :=
    cj.trans_le (e.2.2 C ⟨ci,fun H l r => (a H r.le l).trans_le ck⟩).1
  have ek := d.1.2 E fe ej
  have low : own v i F ≤ own v i A := le_of_not_gt fun hi =>
    ek.not_ge (e.1.2 F fd hi).le
  have ex : ∃ W, fails v W k i ∧ own v j B < own v j W ∧ own v k A ≤ own v k W := by
    by_contra! no
    exact ci.not_ge ((d.2.2 C ⟨cj,fun H l r => (no H l r).trans_le ck⟩).1.trans low)
  obtain ⟨W,w,wj,wk⟩ := ex
  have wf := d.1.2 W w wj
  have fi : own v i F < own v i A := lt_of_not_ge fun af =>
    (wk.trans wf.le).not_gt (a F af fd)
  have qb : qual v j i k B := ⟨g,fun H l r => b H r.le l⟩
  obtain ⟨D,dd⟩ := (MannaLink.oldTarget hs ij.symm ki.symm jk.symm qb d fd).1
  obtain ⟨l,tl⟩ := h D
  exact ⟨tl.trans (dd l),fi,ej,ek,W,w,wj,wk,b W wj.le w,wf⟩

import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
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
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_po_mixed_manna_close_pair

Topic: fair_division   Node: 54d91f9d58c3

Provenance: original. Related work: IN-3423. Partial case of ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684, where Theorem 2 treats two agents. Compare ef1_po_mixed_manna_two_orderings and ef1_po_mixed_manna_intersecting_reversals. Experiment 92779 gives two disjoint strict reversals in every ordered pair. The sufficient condition also permits disputed signs. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Consider any finite number of indivisible items and three agents with arbitrary real additive valuations. Suppose two distinct agents have rows satisfying the following condition in both orders. Writing a for the first row and b for the second, there exists r ≥ 0 such that for every item x with a(x) nonzero, the sum over all items y of max(a(y) − r b(y), 2(r b(y) − a(y))) is at most 3|a(x)|. The scale may differ between orders. The remaining agent is unrestricted. Then a complete allocation exists which is both EF1 and Pareto efficient among integral allocations. EF1 allows deleting at most one item in total, from either of the two bundles in each comparison.
-/

namespace MannaVariation
open MannaBoundary MannaSplit MannaLink MannaTrack MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A : Assignment m}
set_option maxHeartbeats 1100000

noncomputable def cost (a b : ℝ) := max (a - b) (2 * (b - a))

def near (a b : Fin m → ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ x, a x ≠ 0 → (∑ y, cost (a y) (r * b y)) ≤ 3 * |a x|

lemma contract (a b : ℝ) : cost (max a 0) (max b 0) ≤ cost a b := by
  unfold cost
  have e := le_max_left (a-b) (2*(b-a))
  have f := le_max_right (a-b) (2*(b-a))
  rcases le_total a 0 with h|h <;> rcases le_total b 0 with g|g
  · rw [max_eq_right h, max_eq_right g]
    apply max_le <;> linarith
  · rw [max_eq_right h, max_eq_left g]
    apply max_le <;> linarith
  · rw [max_eq_left h, max_eq_right g]
    apply max_le <;> linarith
  · rw [max_eq_left h, max_eq_left g]

lemma clipped (h : near (v i) (v k)) :
    near (MannaUnify.clip v i) (MannaUnify.clip v k) := by
  obtain ⟨r,p,q⟩ := h
  refine ⟨r,p,fun x e => ?_⟩
  have a : MannaUnify.clip v i x = v i x := by
    unfold MannaUnify.clip at e ⊢
    split
    · rfl
    next n =>
      rw [if_neg n] at e
      exact max_eq_left (le_of_not_ge (fun l => e (max_eq_right l)))
  rw [a] at e ⊢
  refine le_trans ?_ (q x e)
  apply sum_le_sum
  intro y _
  unfold MannaUnify.clip
  split
  · exact le_rfl
  rw [mul_max_of_nonneg _ _ p, mul_zero]
  exact contract _ _

lemma share (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (h : quota v i A) :
    (∑ x, v i x) ≤ 3 * value v A i i := by
  obtain ⟨D,f⟩ := h
  unfold own at f
  linarith only [MannaGuarantee.total v i j k ij jk ki D,f i,f j,f k]

lemma spread (v : Profile m) (A : Assignment m) (i k : Fin 3) (r : ℝ) :
    (∑ x, v i x) - r * (∑ x, v k x) + 3 * (r * value v A k k - value v A i k) ≤
      ∑ x, cost (v i x) (r * v k x) := by
  simp only [value,allocation_bundle,sum_filter,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold cost
  by_cases g : A x = k
  · simp only [if_pos g]
    apply le_trans _ (le_max_right _ _)
    linarith
  · simp only [if_neg g,mul_zero,sub_zero,add_zero]
    exact le_max_left _ _

lemma gap (ij : i ≠ j) (f : fails v A i j) :
    ∃ x, v i x ≠ 0 ∧ value v A i i + |v i x| < value v A i j := by
  have ex : ∃ x, (A x = i ∧ v i x < 0) ∨ (A x = j ∧ 0 < v i x) := by
    by_contra! bad
    apply f.1.not_ge
    simp only [value,allocation_bundle,sum_filter]
    apply sum_le_sum
    intro x _
    by_cases a : A x = i
    · simp [a,ij,(bad x).1 a]
    by_cases b : A x = j
    · simp [b,ij.symm,(bad x).2 b]
    simp [a,b]
  obtain ⟨x,hx⟩ := ex
  have d := MannaPayer.eraseFail v A i j f x
  rcases hx with ⟨a,n⟩|⟨a,n⟩
  · refine ⟨x,n.ne,?_⟩
    simp [a,ij] at d
    rw [abs_of_neg n]
    linarith
  · refine ⟨x,n.ne',?_⟩
    simp [a,ij.symm] at d
    rw [abs_of_pos n]
    linarith

lemma impossible (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k)
    (h : near (v i) (v k)) : False := by
  obtain ⟨D,f,⟨a,_⟩,b,_⟩ := mixed_manna_two_quota_failures m v hs hn i j k ij jk ki tri
  obtain ⟨x,e,g⟩ := gap ij f
  obtain ⟨r,p,q⟩ := h
  have z := mul_le_mul_of_nonneg_left (share ki ij jk b) p
  linarith only [g,q x e,share ij jk ki a,z,spread v D i k r,
    MannaGuarantee.total v i j k ij jk ki D]

end MannaVariation

open MannaBoundary MannaSplit MannaTrack MixedManna MannaVariation

theorem ef1_po_mixed_manna_close_pair (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i k : Fin 3) (ne : i ≠ k) (h : near (v i) (v k)) (g : near (v k) (v i)) :
    ∃ A, fair v A ∧ efficient v A := by
  obtain ⟨j,ij,jk⟩ : ∃ j : Fin 3, i ≠ j ∧ j ≠ k := by
    revert ne
    fin_cases i <;> fin_cases k <;> decide
  let u := MannaUnify.clip v
  suffices e : ∃ A, fair u A ∧ efficient u A by
    obtain ⟨A,f,p⟩ := e
    exact ⟨A,MannaUnify.lower v A f p⟩
  have hs : MannaCycle.same u := MannaUnify.clip_sign v
  obtain ⟨A,a⟩ := MannaTrack.existsMax hs ij jk ne.symm
  by_contra hn
  rcases MannaTrack.alternatives hn ij jk ne.symm a with f|f
  · exact MannaVariation.impossible hs hn ij jk ne.symm
      (MannaTrack.rotate hs hn ij jk ne.symm a f) (clipped h)
  · exact MannaVariation.impossible hs hn jk.symm ij.symm ne
      (MannaRays.turn (MannaTrack.rotate hs hn ne jk.symm ij.symm a.swap f)) (clipped g)

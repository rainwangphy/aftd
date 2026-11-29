import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockHistoryBound
import AFTD.Kb.Tcs.PrioritizedBorelReverseStateHistoriesUnique
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Op1385SparseClockArena
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G

/-!
# prioritized_borel_sparse_clock_total_history_bound

Topic: automata   Node: 602f5cb09179

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. Sparse public clock for OP-1385.

Fix a finite state type Q, a three-priority game G, a clock base B greater than one and at least the cardinality of Q, and a finite binary node v. In the padded game, the total number of distinct legal state sequences along v, over all terminal states together, is at most length(v)+1.
-/

def op1385PublicStateHistories {Q : Type} (G : PrioritizedBorelGame Q 3) (v : List Bool) :
    Set (Fin (v.length+1) → Q) := {h | ∃ q, h ∈ op1385StateHistories G v q}

namespace Op1385Clock

theorem sparse_total_histories {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    {B : ℕ} (hB : 1 < B) (hcard : Fintype.card Q ≤ B) (v : List Bool) :
    (op1385PublicStateHistories (arena G B) v).ncard ≤ v.length+1 := by
  classical
  let S := op1385PublicStateHistories (arena G B) v
  have smono : Monotone (slot B) := fun _ _ h => Nat.log_mono_right (Nat.succ_le_succ h)
  let time (i : Fin (slot B v.length)) : Fin (v.length+1) :=
    ⟨start B (i.val+1),by
      have hs := (strict hB).monotone (show i.val+1 ≤ slot B v.length from i.isLt)
      have hh := (inside hB v.length).1
      omega⟩
  let record (h : S) (i : Fin (slot B v.length)) := h.val (time i)
  have idle (h : S) (j : Fin v.length) (ha : ¬active B j.val) :
      h.val j.succ = h.val j.castSucc := by
    obtain ⟨_,hh⟩ := h.property
    obtain ⟨e,he,hv,hq,_,ht⟩ := hh.2.2 j
    have hl : e.source_node.length = j.val := by simp [hv,Nat.min_eq_left j.isLt.le]
    change (if active B e.source_node.length then _ else e.dir = false ∧ e.prio = 0 ∧ e.target_state = e.source_state) at he
    rw [hl,if_neg ha] at he
    exact ht.symm.trans (he.2.2.trans hq)
  have hinj : Function.Injective record := by
    intro f g he
    apply Subtype.ext
    funext j
    have agree (t : ℕ) (ht : t < v.length+1) : f.val ⟨t,ht⟩ = g.val ⟨t,ht⟩ := by
      induction t with
      | zero =>
        obtain ⟨_,hf⟩ := f.property
        obtain ⟨_,hg⟩ := g.property
        exact hf.1.trans hg.1.symm
      | succ t ih =>
        have htv : t < v.length := by omega
        by_cases ha : active B t
        · have hstart : t+1 = start B (slot B t+1) := by
            change t = last B (slot B t) at ha
            exact (congrArg (· + 1) ha).trans (timings hB _).2
          have hs : slot B t < slot B v.length := by
            have hm := smono (show t+1 ≤ v.length by omega)
            rw [hstart,slot_start hB] at hm
            omega
          have hh := congrFun he (⟨slot B t,hs⟩ : Fin (slot B v.length))
          change f.val (time ⟨slot B t,hs⟩) = g.val (time ⟨slot B t,hs⟩) at hh
          have heq : time ⟨slot B t,hs⟩ = ⟨t+1,ht⟩ := Fin.ext hstart.symm
          rwa [heq] at hh
        · exact (idle f ⟨t,htv⟩ ha).trans ((ih (by omega)).trans (idle g ⟨t,htv⟩ ha).symm)
    exact agree j.val j.isLt
  let _ := Fintype.ofFinite S
  have hi := Fintype.card_le_of_injective record hinj
  have hf : S.ncard ≤ (Fintype.card Q)^(slot B v.length) := by
    simpa [Fintype.card_fun,Set.fintypeCard_eq_ncard] using hi
  exact hf.trans ((Nat.pow_le_pow_left hcard _).trans (Nat.pow_log_le_self B (Nat.succ_ne_zero v.length)))

end Op1385Clock

theorem prioritized_borel_sparse_clock_total_history_bound {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    {B : ℕ} (hB : 1 < B) (hcard : Fintype.card Q ≤ B) (v : List Bool) :
    (op1385PublicStateHistories (op1385SparseClockArena G B) v).ncard ≤ v.length+1 := by
  exact Op1385Clock.sparse_total_histories G hB hcard v

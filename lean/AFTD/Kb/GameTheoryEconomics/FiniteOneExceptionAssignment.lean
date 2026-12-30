import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement

/-!
# finite_one_exception_assignment

Topic: fair_division   Node: 06b3f743a4b6

Provenance: helper lemma. OP-7, conditions for a minimal counterexample. Compare the earlier two-good permutation argument for a universal bottom pair and https://hexagonmath.org/2612.11073v1 for the four-good universal boundary. The four-agent free observer guarantee is reported in https://github.com/Nara3544/efx-four-agents-ten-goods/tree/23d62ec14b24c944cd5ac5bab038f9ee4cdbd84b/bottom-layer .

In any finite utility matrix with a distinguished row and a nonnegative bonus for it, one can permute the columns and designate a row s so that every original diagonal utility is preserved, counting the bonus only when s is the distinguished row. No other row envies the designated column before bonuses. If the distinguished row differs from s, it does not envy that column even with the bonus.
-/

open Finset

theorem finite_one_exception_assignment {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℝ)
    (e : α) (d : ℝ) (hd : 0 ≤ d) :
    ∃ (p : Equiv.Perm α) (s : α),
      (∀ i, w i i ≤ w i (p i) + if s = i ∧ i = e then d else 0) ∧
      (∀ i, i ≠ s → w i (p s) ≤ w i (p i)) ∧
      (e ≠ s → w e (p s) + d ≤ w e (p e)) := by
  classical
  let _ : Nonempty α := ⟨e⟩
  let F := univ.filter (fun p : Equiv.Perm α => ∀ i, w i i ≤ w i (p i))
  have hf : F.Nonempty := ⟨Equiv.refl _,by simp [F]⟩
  obtain ⟨p,hp,maxp⟩ := F.exists_max_image (fun p => ∑ i, w i (p i)) hf
  have ir := (mem_filter.mp hp).2
  let src := fun j => ∀ i, w i (p j) ≤ w i (p i)
  have diag (s i) : w i i ≤ w i (p i) + if s = i ∧ i = e then d else 0 := by
    apply (ir i).trans
    split <;> simp [hd]
  by_cases he : src e
  · exact ⟨p,e,diag e,fun i _ => he i,fun h => (h rfl).elim⟩
  by_cases easy : ∃ s, src s ∧ w e (p s) + d ≤ w e (p e)
  · obtain ⟨s,hs,h⟩ := easy
    exact ⟨p,s,diag s,fun i _ => hs i,fun _ => h⟩
  let W := fun i j => w i (p j) + if i = e ∧ src j then d else 0
  have same (i) : W i i = w i (p i) := by
    by_cases h : i = e
    · subst i; simp [W,he]
    simp [W,h]
  have improves (j) : ∃ i, W i i < W i j := by
    by_cases h : src j
    · refine ⟨e,?_⟩
      rw [same,show W e j = w e (p j) + d by simp [W,h]]
      exact lt_of_not_ge fun h' => easy ⟨j,h,h'⟩
    unfold src at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    rw [same]
    unfold W
    split <;> linarith
  obtain ⟨q,hq,k,hk⟩ := finite_envy_cycle_improvement W improves
  have no (i) (hi : i ≠ e) : w i (p i) ≤ w i (p (q i)) := by
    simpa [same,show W i (q i) = w i (p (q i)) by simp [W,hi]] using hq i
  have target : src (q e) := by
    by_contra hn
    have undo (i) : W i (q i) = w i (p (q i)) := by
      by_cases hi : i = e
      · subst i; simp [W,hn]
      simp [W,hi]
    have le (i) : w i (p i) ≤ w i (p (q i)) := by
      rw [← same i,← undo]; exact hq i
    have hq' : q.trans p ∈ F := mem_filter.mpr ⟨mem_univ _,fun i => (ir i).trans (le i)⟩
    rw [same,undo] at hk
    exact (not_lt_of_ge (maxp (q.trans p) hq')) (sum_lt_sum (fun i _ => le i)
      ⟨k,mem_univ _,hk⟩)
  refine ⟨q.trans p,e,?_,fun i hi => (target i).trans (no i hi),fun h => (h rfl).elim⟩
  intro i
  apply (ir i).trans
  rw [← same]
  rw [show (q.trans p) i = p (q i) from rfl]
  by_cases hi : i = e
  · subst i; simpa [W,target,he] using hq e
  simpa [W,hi] using hq i

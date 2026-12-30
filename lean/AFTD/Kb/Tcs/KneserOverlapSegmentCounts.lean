import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWalkDirection

/-!
# kneser_overlap_segment_counts

Topic: combinatorics   Node: 7ecbf0979425

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For each integer walk w in a finite set S choose an orientation d(w)=±1 with d(w)(w(t)−w(t+m))=z, and suppose all m steps have unit size. Whenever the oriented walk increases at t and decreases at t+j with j<m, subtracting 2d(w) throughout times t+1 to t+j keeps the walk in S with orientation unchanged. Then twice m times the number of oriented walks descending at t is at least |S|(m+z).
-/

open Finset in
theorem kneser_overlap_segment_counts (S : Finset (ℕ → ℤ))
    (t m : ℕ) (d : (ℕ → ℤ) → ℤ) (z : ℤ)
    (sign : ∀ w ∈ S, d w = 1 ∨ d w = -1)
    (step : ∀ w ∈ S, ∀ j < m, w (t+j+1) = w (t+j)+1 ∨ w (t+j+1) = w (t+j)-1)
    (dist : ∀ w ∈ S, d w * (w t - w (t+m)) = z)
    (legal : ∀ w ∈ S, ∀ j < m, w (t+1) = w t + d w → w (t+j+1) = w (t+j) - d w →
      let v (a : ℕ) := if t < a ∧ a ≤ t+j then w a - 2*d w else w a
      v ∈ S ∧ d v = d w) :
    (S.card : ℤ) * (m+z) ≤
      2 * m * ((S.filter fun w => d w * w (t+1) < d w * w t).card : ℤ) := by
  classical
  let P (w : ℕ → ℤ) (a : ℕ) := d w * w a
  have inc (w) (hw : w ∈ S) (j) (hj : j < m) :
      P w (t+j+1) = P w (t+j)+1 ∨ P w (t+j+1) = P w (t+j)-1 := by
    have := step w hw j hj
    rcases sign w hw with h|h <;> simp only [P,h,one_mul,neg_mul] <;> omega
  apply kneser_overlap_walk_direction S P t m z inc
    (fun w hw => by unfold P; rw [← mul_sub]; exact dist w hw)
  intro j hj
  let f (w : ℕ → ℤ) (a : ℕ) := if t < a ∧ a ≤ t+j then w a - 2*d w else w a
  let g (w : ℕ → ℤ) (a : ℕ) := if t < a ∧ a ≤ t+j then w a + 2*d w else w a
  have ok (w) (hw : w ∈ S) (h : P w (t+j+1) < P w (t+j)) (b : ¬ P w (t+1) < P w t) :
      f w ∈ S ∧ d (f w) = d w ∧ P (f w) (t+1) < P (f w) t ∧
      ¬ P (f w) (t+j+1) < P (f w) (t+j) := by
    have jp : 0 < j := by
      by_contra! n
      simp only [show j = 0 by omega,Nat.add_zero] at h
      exact b h
    have u := step w hw 0 (by omega)
    simp only [Nat.add_zero] at u
    have v := step w hw j hj
    have first : w (t+1) = w t + d w := by
      rcases sign w hw with e|e <;> simp only [P,e,one_mul,neg_mul] at b ⊢ <;> omega
    have last : w (t+j+1) = w (t+j) - d w := by
      rcases sign w hw with e|e <;> simp only [P,e,one_mul,neg_mul] at h ⊢ <;> omega
    have valid : f w ∈ S ∧ d (f w) = d w := legal w hw j hj first last
    refine ⟨valid.1,valid.2,?_⟩
    simp only [P,valid.2]
    rcases sign w hw with e|e <;>
      simp only [f,e,one_mul,neg_mul,if_pos (show t < t+1 ∧ t+1 ≤ t+j by omega),
        if_neg (show ¬(t < t ∧ t ≤ t+j) by omega),if_pos (show t < t+j ∧ t+j ≤ t+j by omega),
        if_neg (show ¬(t < t+j+1 ∧ t+j+1 ≤ t+j) by omega)] <;> omega
  refine ⟨f,?_,fun w hw h b => ⟨(ok w hw h b).1,(ok w hw h b).2.2⟩⟩
  have undo (w) (hw : w ∈ S) (h : P w (t+j+1) < P w (t+j)) (b : ¬ P w (t+1) < P w t) :
      g (f w) = w := by
    funext a
    simp only [g,(ok w hw h b).2.1,f]
    split <;> omega
  intro w hw v hv e
  obtain ⟨hw,h,b⟩ := mem_filter.mp hw
  obtain ⟨hv,h',b'⟩ := mem_filter.mp hv
  exact (undo w hw h b).symm.trans ((congrArg g e).trans (undo v hv h' b'))

import AFTD.Prelude
import AFTD.Kb.Tcs.VoronoiLineReplyScore

/-!
# voronoi_line_score_bound

Topic: combinatorics   Node: fd5b8df675e7

Provenance: helper lemma. arXiv:2609.24936v1, Theorem 3. Union bound for the reply.

If each real site beats P on at most B voters of V then a finite reply Q wins at most |Q|B votes counted with multiplicity.
-/

theorem voronoi_line_score_bound (V : Multiset ℝ) (P Q : Finset ℝ) (B : ℕ)
    (h : ∀ q : ℝ, (V.filter (fun x => ∀ p ∈ P, |x-q| < |x-p|)).card ≤ B) :
    voronoi_line_reply_score V P Q ≤ Q.card * B := by
  induction Q using Finset.induction_on with
  | empty => simp [voronoi_line_reply_score]
  | @insert q Q hq ih =>
    rw [Finset.card_insert_of_notMem hq, Nat.succ_mul, Nat.add_comm]
    have ht := Nat.add_le_add (h q) ih
    unfold voronoi_line_reply_score at ht ⊢
    rw [← Multiset.card_add, Multiset.filter_add_filter, Multiset.card_add] at ht
    refine le_trans (Multiset.card_le_card ?_) (le_trans (Nat.le_add_right _ _) ht)
    apply Multiset.monotone_filter_right
    intro x hx
    obtain ⟨z,hz,hw⟩ := hx
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inl hw
    · exact Or.inr ⟨z,hz,hw⟩

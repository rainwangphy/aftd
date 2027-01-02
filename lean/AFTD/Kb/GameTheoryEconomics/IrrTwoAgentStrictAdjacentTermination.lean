import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IrrVirtualResidualTransfer
import AFTD.Kb.GameTheoryEconomics.IrrAdjacentGainDecomposition
import AFTD.Kb.GameTheoryEconomics.IsAdjacentSwapBid
import AFTD.Kb.GameTheoryEconomics.RoundRobinSequence
import AFTD.Kb.GameTheoryEconomics.PickingSequenceOutcome

/-!
# irr_two_agent_strict_adjacent_termination

Topic: fair_division   Node: 13c7f0157519

Provenance: original. Related work: IN-4002. OP-339, arXiv:2610.23040 Conjecture 3.14 and Appendix A.3. The paper treats four goods. See state/campaigns/iterated_round_robin_two_agents_adjacent_swaps_converges/virtual.md and experiment 102841.

For every positive number m of goods, two agents and arbitrary real item values v, there is no infinite sequence of pairs of rankings with the following property. At each step one of the agents changes its ranking by a swap of consecutive positions, keeping the other ranking unchanged, and thereby strictly increases the sum of its own item values in its own bundle from the alternating round-robin allocation starting with agent zero. There is no condition on the initial rankings and the move need not be best among improving moves.
-/

set_option maxHeartbeats 1000000
namespace RRV
open Finset
variable {m : ℕ} [NeZero m] {b c : B m} {i : I} {x y : G m}

lemma score_common (b : B m) (v : G m → ℝ) (i : I) (x : G m) :
    score b v i (insert x (down b x)) = v x := by
  have all (j : I) : top b j (insert x (down b x)) = x := by
    apply top_eq b j (mem_insert_self _ _)
    intro y hy ne
    exact mem_down.mp ((mem_insert.mp hy).resolve_left ne) j
  have hs : (insert x (down b x)).Nonempty := ⟨x,mem_insert_self _ _⟩
  rw [score, pay_step b v i (opp i) hs, if_neg (opp_ne i),opp_opp,all i,all (opp i)]
  ring

noncomputable def potential (v : I → G m → ℝ) (b : B m) (k : ℕ) : ℝ :=
  ∑ p : G m, score b (v (start m k)) (start m k) (residual b k p)

def Drop (P Q : ℕ → ℝ) : Prop := ∃ k, Q k < P k ∧ ∀ l, l < k → P l = Q l

lemma Swing.still (e : Swing b c i x y) {k : ℕ} (hk : k ≤ (down b x).card)
    (p : G m) (eq : residual b k p = residual c k p) (v : G m → ℝ) (j : I) :
    score b v j (residual b k p) = score c v j (residual c k p) := by
  rw [← eq]
  refine e.toPair.score_eq (fun hx => ?_) v j
  obtain ⟨hs,h⟩ := residual_lower b k p
  exact ((lt_irrefl _ ((down_inside hs hx).trans_le (h.trans hk)))).elim

lemma Swing.prior (e : Swing b c i x y) (v : I → G m → ℝ) (l : ℕ)
    (hl : l < (down b x).card) : potential v b l = potential v c l := by
  apply sum_congr rfl
  intro p _
  rcases (irr_virtual_residual_transfer e hl.le).1 p with g|g
  · exact e.still hl.le p g _ _
  exact (hl.ne g.1).elim

lemma Swing.sign (e : Swing b c i x y) (v : I → G m → ℝ) :
    (v i x < score b (v i) i (down b x) → Drop (potential v b) (potential v c)) ∧
    (score b (v i) i (down b x) < v i x → Drop (potential v c) (potential v b)) := by
  let k := (down b x).card
  have h := irr_virtual_residual_transfer e (le_refl k)
  have time : start m k = i := e.time
  let f (r : B m) (p : G m) := score r (v i) i (residual r k p)
  have fp (r : B m) : potential v r k = ∑ p : G m, f r p := by
    unfold potential
    rw [time]
  have pivot : f b x = score b (v i) i (down b x) ∧ f c x = v i x := by
    unfold f k
    rw [h.2.1,h.2.2,score_common]
    exact ⟨rfl,rfl⟩
  have alt (p : G m) : f b p = f c p ∨ (f b p = f b x ∧ f c p = f c x) := by
    rcases h.1 p with eq | ⟨_,u,w⟩
    · exact .inl (e.still (le_refl k) p eq _ _)
    right
    rw [pivot.1,pivot.2]
    unfold f
    rw [u,w,score_common]
    exact ⟨rfl,rfl⟩
  constructor
  · intro better
    refine ⟨k,?_,e.prior v⟩
    rw [fp,fp]
    have lt : f c x < f b x := by rw [pivot.1,pivot.2]; exact better
    refine Finset.sum_lt_sum ?_ ⟨x,mem_univ _,lt⟩
    intro p _
    rcases alt p with eq|⟨q,r⟩
    · exact eq.ge
    rw [q,r]
    exact lt.le
  intro better
  refine ⟨k,?_,fun l hl => (e.prior v l hl).symm⟩
  rw [fp,fp]
  have lt : f b x < f c x := by rw [pivot.1,pivot.2]; exact better
  refine Finset.sum_lt_sum ?_ ⟨x,mem_univ _,lt⟩
  intro p _
  rcases alt p with eq|⟨q,r⟩
  · exact eq.le
  rw [q,r]
  exact lt.le

lemma Drop.trans {P Q R : ℕ → ℝ} (u : Drop P Q) (w : Drop Q R) : Drop P R := by
  obtain ⟨a,h,f⟩ := u
  obtain ⟨d,g,j⟩ := w
  rcases lt_trichotomy a d with n|rfl|n
  · exact ⟨a,(j a n) ▸ h,fun t ht => (f t ht).trans (j t (ht.trans n))⟩
  · exact ⟨a,g.trans h,fun t ht => (f t ht).trans (j t ht)⟩
  exact ⟨d,by rw [f d n]; exact g,fun t ht => (f t (ht.trans n)).trans (j t ht)⟩

lemma drops_end {α : Type} [Finite α] (f : ℕ → α) (P : α → ℕ → ℝ)
    (h : ∀ t, Drop (P (f t)) (P (f (t+1)))) : False := by
  have whole {a b : ℕ} (lt : a < b) : Drop (P (f a)) (P (f b)) := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases p : a = b
      · subst a
        exact h b
      exact (ih (by omega)).trans (h b)
  have ne {a b : ℕ} (lt : a < b) : f a ≠ f b := by
    obtain ⟨k,g,_⟩ := whole lt
    intro eq
    rw [eq] at g
    exact (lt_irrefl _ g)
  apply not_injective_infinite_finite f
  intro a b eq
  exact le_antisymm (le_of_not_gt (fun lt => ne lt eq.symm)) (le_of_not_gt (fun lt => ne lt eq))
end RRV

open RRV Finset

theorem irr_two_agent_strict_adjacent_termination (m : ℕ) [NeZero m]
    (v : Fin 2 → Fin m → ℝ) :
    ¬ ∃ f : ℕ → (Fin 2 → Fin m ≃ Fin m), ∀ t, ∃ i : Fin 2,
      is_adjacent_swap_bid (f t) i (f (t+1) i) ∧
      f (t+1) = Function.update (f t) i (f (t+1) i) ∧
      (∑ g ∈ picking_sequence_outcome (round_robin_sequence 2 m) (f t) i, v i g) <
      (∑ g ∈ picking_sequence_outcome (round_robin_sequence 2 m) (f (t+1)) i, v i g) := by
  rintro ⟨f,h⟩
  apply drops_end f (potential v)
  intro t
  obtain ⟨i,a,c,g⟩ := h t
  obtain ⟨x,y,⟨e,l⟩|⟨e,l⟩⟩ := irr_adjacent_gain_decomposition _ _ i (v i) a c g
  · exact (e.sign v).1 l
  exact (e.sign v).2 l

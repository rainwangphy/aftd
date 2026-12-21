import AFTD.Prelude
import AFTD.Kb.Tcs.TwoMarksPerBallBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# burning_two_mark_obstruction_delay

Topic: graphs   Node: 1fce559d370c

Provenance: helper lemma. OP-3811, delay threshold consequence of two_marks_per_ball_bound for the counting method of arXiv:2612.24508 Section 3.2.

Let G be a connected simple graph on a finite vertex type V. Let q, W and B be natural numbers with q ≥ 2, W positive, (q−1)W < B ≤ qW, and |V|W ≤ B². Let M be a finite set of vertices such that for each vertex x at most two vertices of M are at graph distance strictly less than q from x. If M has more than 2B−W vertices, then W ≥ 2q+1.
-/

theorem burning_two_mark_obstruction_delay {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hg : G.Connected) (q W B : ℕ) (hq : 2 ≤ q) (hw : 0 < W)
    (hl : (q-1)*W < B) (hu : B ≤ q*W) (hn : Fintype.card V * W ≤ B^2)
    (M : Finset V) (hM : ∀ x, (M.filter fun y => G.dist x y < q).card ≤ 2)
    (obstruction : 2*B - W < M.card) :
    2*q+1 ≤ W := by
  have hqw : q*W < B + W := by
    rw [Nat.sub_mul,one_mul] at hl
    omega
  have hbw : W < B := by nlinarith [Nat.mul_le_mul_right W hq]
  have bound : 2 * B + 1 ≤ M.card + W := by omega
  have hnq : q < Fintype.card V := by
    have := M.card_le_univ
    have h1 : q ≤ B := by
      have : q-1 ≤ (q-1)*W := Nat.le_mul_of_pos_right _ hw
      omega
    omega
  have hp := two_marks_per_ball_bound G hg q hq hnq M hM
  have count : (2*q+1)*(2*B+1) ≤ 4*Fintype.card V + (2*q+1)*W := by
    nlinarith [Nat.mul_le_mul_left (2*q+1) bound]
  have c := Nat.mul_le_mul_right W count
  by_contra! small
  have d := Nat.mul_le_mul_left W (show W + 1 ≤ 2*q+1 by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hu
  have sp := Nat.mul_le_mul_left s (show 2*W ≤ 4*B by omega)
  have e := congrArg (fun z : ℕ => 4*B*z) hs
  have e' := congrArg (fun z : ℕ => 2*W*z) hs
  change 4*B*(q*W) = 4*B*(B+s) at e
  change 2*W*(q*W) = 2*W*(B+s) at e'
  nlinarith only [c,d,hn,sp,hw,e,e']

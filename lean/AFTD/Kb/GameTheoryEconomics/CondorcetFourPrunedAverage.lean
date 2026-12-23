import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedResampling

/-!
# condorcet_four_pruned_average

Topic: social_choice   Node: b4593d47c313

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

For an input vector independent of all marks in the queried set, the next bound on expected price is the previous bound plus the new charge constant. This holds for up to four slots with an arbitrary joint law on their inputs when each satisfies the earlier bound.
-/

open Finset
set_option maxHeartbeats 3800000

theorem condorcet_four_pruned_average
    {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (hn : 0 < N)
    (Q : Finset X) (size : Q.card ≤ 4)
    (t : Fin N → ℕ) (T : ℕ → ℕ) (clk : ∀ z, T z = (univ.filter (fun i => z < t i)).card)
    (t0 : T 0 = N) (m : (X → Fin N) → X → ℕ)
    (out : ∀ u v, (∀ x ∉ Q, u x = v x) → m u = m v)
    (p q : ℕ → ℝ) (p0 : p N = 0) (c C : ℝ) (hc : 0 ≤ C)
    (rule : ∀ x : List ℕ, x.length ≤ 4 → (∀ k ∈ x, k ≤ N) →
        x.foldr (fun (k : ℕ) (v : ℝ) => (k:ℝ)/N * p k + (1-(k:ℝ)/N)*v) 0 ≤ c + (x.map q).sum / 4)
    (prev : ∀ x ∈ Q, (∑ u, q (T (m u x))) ≤ (Fintype.card (X → Fin N):ℝ)*C) :
    (∑ u : X → Fin N, p (T (Q.sup fun x => if m u x < t (u x) then m u x else 0))) ≤
      (Fintype.card (X → Fin N):ℝ)*(c+C) := by
  classical
  let U := X → Fin N
  let V : ℝ := Fintype.card U
  let g (u v : U) := p (T (Q.sup fun x => if m u x < t (v x) then m u x else 0))
  have h1 (u v w : U) (h : ∀ x ∉ Q, u x = v x) : g u w = g v w := by
    unfold g
    rw [out u v h]
  have h2 (u v w : U) (h : ∀ x ∈ Q, u x = v x) : g w u = g w v := by
    apply congrArg (fun k => p (T k))
    apply Finset.sup_congr rfl
    intro x hx
    rw [h x hx]
  have cond (u : U) : (∑ v, g u v) ≤ V * (c + (∑ y ∈ Q, q (T (m u y)))/4) := by
    let S (x : X) := univ.filter fun i => m u x < t i
    have b := condorcet_four_singleton_gate_expectation hn Q size S (m u) T t0
        (fun x _ => (clk _).symm) p q p0 c rule
    simpa only [g,S,mem_filter,mem_univ,true_and] using b
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have pos : 0 < V := by unfold V; positivity
  have budget : (∑ u : U, ∑ x ∈ Q, q (T (m u x))) ≤ 4*(V*C) := by
    rw [sum_comm]
    apply (sum_le_sum prev).trans
    rw [sum_const,nsmul_eq_mul]
    have h : (Q.card:ℝ) ≤ 4 := by exact_mod_cast size
    exact mul_le_mul_of_nonneg_right h (mul_nonneg pos.le hc)
  change (∑ u, g u u) ≤ V*(c+C)
  apply le_of_mul_le_mul_left _ pos
  rw [show V * (∑ u, g u u) = ∑ u, ∑ v, g u v from condorcet_pruned_resampling Q g h1 h2]
  apply (sum_le_sum (s:=univ) (fun u _ => cond u)).trans
  rw [←Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ pos.le
  change V*c + _ ≤ _
  linarith

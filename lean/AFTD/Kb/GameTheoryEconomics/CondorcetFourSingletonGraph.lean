import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFourClockComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetFourPrunedAverage

/-!
# condorcet_four_singleton_graph

Topic: social_choice   Node: 55003f4a1f2c

Provenance: helper lemma. OP-4157, IN-2582. Four-child fold obstruction test, using the shared-branch pruning argument from IN-2563 with new single-input prices and the integer recurrence of condorcet_pruned_prices. The election question is related to https://hexagonmath.org/pdf/2611.00898v1 .

With 4800000 marks and widely spaced cutoffs, every finite acyclic graph with at most four children per vertex has exact fold scores on the active vertices, zero elsewhere. For any query of size at most four the expected number of cutoffs at or below its maximum is at most 2494944.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem condorcet_four_singleton_graph
    {X : Type} [Fintype X] [DecidableEq X] {b : ℕ} (hb : 0 < b)
    (t : Fin 4800000 → ℕ) (lo : ∀ i, 0 < t i)
    (sep : ∀ i j, i < j → 8*t i + 8*b < t j)
    (ch : X → Finset X) (deg : ∀ x, (ch x).card ≤ 4)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x)
    (H : Finset X) :
    ∃ A : (X → Fin 4800000) → X → ℕ,
      (∀ u x, A u x = if x ∈ H then 0 else
        let m := (ch x).sup (A u)
        let z := min m (2*t (u x)-m)
        min (4*b*b) (z+8*b-z/b)) ∧
      ∀ Q : Finset X, Q.card ≤ 4 →
        (∑ u, (4800000 - ((univ.filter (fun i => Q.sup (A u) < t i)).card:ℝ))) ≤
          (Fintype.card (X → Fin 4800000):ℝ)*2494944 := by
  classical
  obtain ⟨A,step,blind,prune⟩ := condorcet_four_silenced_scores ch dag hb t
  obtain ⟨p,c,base,slope,total,rule⟩ := condorcet_four_singleton_prices
  let U := X → Fin 4800000
  let V : ℝ := Fintype.card U
  let T (z : ℕ) := (univ.filter (fun i => z < t i)).card
  have cap (z) : T z ≤ 4800000 := card_finset_fin_le _
  have t0 : T 0 = 4800000 := by simp [T,lo]
  let good (l : ℕ) (C : ℝ) := ∀ (S Q : Finset X), Q.card ≤ 4 →
    (∑ u : U, p l (T (Q.sup (A S u)))) ≤ V*C
  have advance (l : ℕ) (hl : l < 4) (C : ℝ) (hc : 0 ≤ C) (prior : good (l+1) C) :
      good l (c l+C+24) := by
    intro S Q size
    let J (x : X) := if x ∈ S then (∅ : Finset X) else ch x
    let m (u : U) (x : X) := (J x).sup (A (S ∪ Q) u)
    let B (u : U) (x : X) := if x ∈ S then 0 else
        let w := (ch x).sup (A (S ∪ Q) u)
        let z := min w (2*t (u x)-w)
        min (4*b*b) (z+8*b-z/b)
    have out (u v : U) (h : ∀ x ∉ Q, u x = v x) : m u = m v := by
      have e := blind (S ∪ Q) u v (fun x hx => h x (fun a => hx (mem_union_right _ a)))
      unfold m
      rw [e]
    have free (u : U) (x) (hx : x ∈ Q) (i) : m (Function.update u x i) x = m u x := by
      have eq := out (Function.update u x i) u (fun y hy =>
        Function.update_of_ne (show y ≠ x from fun e => hy (e.symm ▸ hx)) _ _)
      exact congrFun eq x
    have pruned (u : U) : Q.sup (A S u) ≤ 4*Q.sup (B u) ∧ Q.sup (B u) ≤ 2*Q.sup (A S u) := by
      exact ⟨(prune S Q u).1.trans (Nat.mul_le_mul_right _ size),(prune S Q u).2⟩
    have pass (u : U) (safe : ∀ x ∈ Q, ¬(t (u x) ≤ m u x ∧ m u x ≤ 2*t (u x))) :
        Nat.dist (Q.sup (B u)) (Q.sup fun x => if m u x < t (u x) then m u x else 0) ≤ 8*b := by
      apply FoldDAG.close
      intro x hx
      have s := safe x hx
      by_cases h : x ∈ S
      · simp [B,m,J,h,Nat.dist]
      have e : B u x =
          let w := m u x
          let z := min w (2*t (u x)-w)
          min (4*b*b) (z+8*b-z/b) := by simp [B,m,J,h]
      rw [e]
      dsimp only
      by_cases f : m u x < t (u x)
      · rw [if_pos f,min_eq_left (show m u x ≤ 2*t (u x)-m u x by omega)]
        have a := Nat.div_le_self (m u x) b
        have hhi : m u x ≤ 4*b*b := by
          have := step (S ∪ Q) u
          unfold m
          refine Finset.sup_le fun y _ => ?_
          rw [this y]
          split
          · exact Nat.zero_le _
          · exact min_le_left _ _
        have small := Nat.div_le_of_le_mul (show m u x ≤ b*(4*b) by rw [mul_comm b];exact hhi)
        have le : m u x ≤ min (4*b*b) (m u x+8*b-m u x/b) := le_min hhi (by omega)
        rw [Nat.dist_eq_sub_of_le_right le]
        exact Nat.sub_le_iff_le_add.mpr ((min_le_right _ _).trans ((Nat.sub_le _ _).trans (le_of_eq (Nat.add_comm _ _))))
      · rw [if_neg f,show 2*t (u x)-m u x = 0 by omega,_root_.min_zero,Nat.zero_div]
        unfold Nat.dist
        omega
    have app := condorcet_four_clock_comparison Q size t sep T (fun _ => rfl)
      (p l) (slope l hl).2 m free (fun u => Q.sup (A S u)) (fun u => Q.sup (B u)) pruned pass
    have more := condorcet_four_pruned_average (by decide : 0 < 4800000) Q size t T (fun _ => rfl)
      t0 m out (p l) (p (l+1)) (slope l hl).1 (c l) C hc (rule l hl)
      (fun x _ => prior (S ∪ Q) (J x) (by unfold J; split; simp; exact deg x))
    apply app.trans
    apply (add_le_add_left more _).trans
    change V*((c l:ℝ)+C) + 24*V ≤ _
    exact le_of_eq (by ring)
  have last : good 4 0 := by
    intro S Q _
    rw [mul_zero]
    apply le_of_eq
    exact sum_eq_zero (fun u _ => (base _ (cap _)).2)
  have h3 := advance 3 (by decide) 0 le_rfl last
  have pos (l : ℕ) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ (c l:ℝ)+y+24 :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _) hy) (by norm_num)
  have h2 := advance 2 (by decide) _ (pos 3 0 le_rfl) h3
  have h1 := advance 1 (by decide) _ (pos 2 _ (pos 3 0 le_rfl)) h2
  have h0 := advance 0 (by decide) _ (pos 1 _ (pos 2 _ (pos 3 0 le_rfl))) h1
  refine ⟨A H,step H,fun Q size => ?_⟩
  have v := h0 H Q size
  have ct : (c 0:ℝ)+c 1+c 2+c 3 = 2494848 := by exact_mod_cast total
  have e (u : U) := (base _ (cap (Q.sup (A H u)))).1
  simp_rw [e] at v
  apply v.trans
  apply le_of_eq
  apply congrArg (fun y : ℝ => V*y)
  linarith

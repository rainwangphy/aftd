import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionStrictTail
import AFTD.Kb.GameTheoryEconomics.LeastPreperiod
import AFTD.Kb.GameTheoryEconomics.LeastEventualPeriodNat
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy
import AFTD.Kb.GameTheoryEconomics.ThreeMoveSubtractionPhaseSuccessor

/-!
# op_4360_statement

Topic: combinatorial_games   Node: 9c47c8c90ce5

Provenance: formalization of a published result. Source: arXiv:2612.36820 Section 9, paragraph 2 -- Equality of Outcome and Grundy Periods in Three-Move Subtraction Games

Open Problem OP-4360: In any three-move subtraction game with move set S = {x, y, z} where 1 ≤ x < y < z, let p be the least eventual Grundy period. The excess preperiod between the least preperiod of the Grundy sequence and that of the outcome sequence with respect to p is strictly less than y + (M - 2) * x, where M = (y + z) / gcd(x, y + z).
-/

/-- Open Problem OP-4360: in three-move subtraction games, the excess preperiod μ_G - μ is strictly less than y + (M-2)x. -/
theorem op_4360_statement (x y z : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) :
    let S : Set ℕ := {x, y, z}
    let p := least_eventual_period_nat (subtraction_grundy S)
    let M := (y + z) / Nat.gcd x (y + z)
    least_preperiod (subtraction_grundy S) p - least_preperiod (fun n => decide (subtraction_grundy S n ≠ 0)) p <
      y + (M - 2) * x := by
  intro S p M
  let G := subtraction_grundy S
  let O := fun n => decide (G n ≠ 0)
  let μ := least_preperiod O p
  let B := y+(M-2)*x
  change least_preperiod G p - μ < B
  have pos : 0 < B := by dsimp [B]; omega
  by_cases eg : {l : ℕ | ∀ n ≥ l, G (n+p) = G n}.Nonempty
  case neg =>
    unfold least_preperiod
    rw [Set.not_nonempty_iff_eq_empty.mp eg, Nat.sInf_empty]
    omega
  have eo : {l : ℕ | ∀ n ≥ l, O (n+p) = O n}.Nonempty := by
    obtain ⟨l,h⟩ := eg
    refine ⟨l,?_⟩
    change ∀ n ≥ l, G (n+p) = G n at h
    intro n hn
    simp [O,h n hn]
  have ot : ∀ n ≥ μ, O (n+p) = O n := Nat.sInf_mem eo
  have bound : least_preperiod G p ≤ μ+B-1 := by
    apply Nat.sInf_le
    intro n hn
    by_cases hp : p = 0
    · rw [hp,add_zero]
    have R := TriGame.valid hx hxy hyz
    have eq (i : ℕ) : TriGame.seq x y z i = G i := by simp [TriGame.seq,G,S]
    have per (i : ℤ) (hi : μ ≤ i) :
        TriGame.seq x y z (i+p) = 0 ↔ TriGame.seq x y z i = 0 := by
      lift i to ℕ using (show 0 ≤ i by omega)
      rw [← Nat.cast_add,eq,eq]
      have e := ot i (by omega)
      simp only [O,decide_eq_decide] at e
      tauto
    rw [← eq,← eq, Nat.cast_add]
    apply three_move_subtraction_strict_tail R (by omega) per _ (by omega)
    have q : M*x ≤ (M-2)*x+2*x := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right x (by omega)
    change (μ:ℤ)+y+(M:ℤ)*x ≤ (n:ℤ)+1+2*x
    change μ+B-1 ≤ n at hn
    dsimp [B] at hn
    exact_mod_cast (show μ+y+M*x ≤ n+1+2*x by omega)
  omega

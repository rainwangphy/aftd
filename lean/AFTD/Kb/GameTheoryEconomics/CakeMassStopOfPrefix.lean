import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_mass_stop_of_prefix

Topic: fair_division   Node: 5238bf480954

Provenance: helper lemma. OP-4379, proof of cake_cut_minimax_threshold, session 1. Uses the finite-table approach from cake_finite_query_game_criterion.

A complete list of cells satisfies the mass stopping rule when nondecreasing prefix indices delimit output pieces having exactly their row values, and the output meets the cap and envy conditions.
-/

theorem cake_mass_stop_of_prefix {n k : ℕ} {ε : ℝ} {C : WithTop ℕ}
    (s : List (Fin n → ℝ)) (μ : Fin n → MeasureTheory.Measure ℝ)
    (t : ℕ → ℝ) (o : Fin k → Fin n) (d : ℕ → ℕ)
    (d0 : d 0 = 0) (dk : d k = s.length) (dm : ∀ j < k, d j ≤ d (j+1))
    (val : ∀ (j : Fin k) (i : Fin n), (μ i).real (Set.Icc (t j) (t (j+1))) =
      (∑ l : Fin s.length, if l.val < d (j.val+1) then s.get l i else 0) -
      (∑ l : Fin s.length, if l.val < d j.val then s.get l i else 0))
    (cap : ∀ i, ((Finset.univ.filter fun r => o r = i).card : WithTop ℕ) ≤ C)
    (fair : ∀ i j, cake_piece_value μ k t o i j ≤ cake_piece_value μ k t o i i + ε) :
    cake_mass_stop ε C s := by
  classical
  have ordered {a b : ℕ} (ab : a ≤ b) (bk : b ≤ k) : d a ≤ d b := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (dm b bk)
  let r := fun l : Fin s.length => Nat.findGreatest (fun j => d j ≤ l.val) k
  have left (l : Fin s.length) : d (r l) ≤ l.val :=
    Nat.findGreatest_spec (P := fun j => d j ≤ l.val) (Nat.zero_le k) (by simp [d0])
  have bound (l : Fin s.length) : r l < k := by
    have top : r l ≤ k := Nat.findGreatest_le _
    have lo := left l
    rcases top.eq_or_lt with e|e
    · rw [e,dk] at lo
      exact (l.isLt.not_ge lo).elim
    exact e
  let g : Fin s.length → Fin k := fun l => ⟨r l,bound l⟩
  have gm : Monotone g := by
    intro a b h
    exact Nat.le_findGreatest (P := fun j => d j ≤ b.val) (bound a).le ((left a).trans h)
  have cut (l : Fin s.length) (b : ℕ) (bk : b ≤ k) : l.val < d b ↔ (g l).val < b := by
    constructor
    · intro h
      exact lt_of_not_ge fun e => h.not_ge ((ordered e (bound l).le).trans (left l))
    intro h
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => d j ≤ l.val) h bk)
  have mass (j : Fin k) (i : Fin n) :
      (μ i).real (Set.Icc (t j) (t (j+1))) =
      ∑ l : Fin s.length, if j = g l then s.get l i else 0 := by
    rw [val,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    simp only [cut l (j.val+1) j.isLt,cut l j.val j.isLt.le]
    rcases lt_trichotomy (g l).val j.val with lt|eq|gt
    · rw [if_pos (by omega),if_pos lt,if_neg (show j ≠ g l by omega),sub_self]
    · rw [if_pos (by omega),if_neg (by omega),if_pos (Fin.ext eq.symm),sub_zero]
    rw [if_neg (by omega),if_neg (by omega),if_neg (show j ≠ g l by omega),sub_zero]
  have pieces (i a : Fin n) : cake_piece_value μ k t o i a =
      ∑ l : Fin s.length, if o (g l) = a then s.get l i else 0 := by
    calc
      _ = ∑ j : Fin k, ∑ l : Fin s.length,
          if j = g l then (if o (g l) = a then s.get l i else 0) else 0 := by
        unfold cake_piece_value
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [mass]
        by_cases e : o j = a
        · rw [if_pos e]
          refine Finset.sum_congr rfl ?_
          intro l _
          by_cases hj : j = g l
          · simp only [← hj,e,if_true]
          simp only [if_neg hj]
        rw [if_neg e]
        symm
        refine Finset.sum_eq_zero ?_
        intro l _
        by_cases hj : j = g l
        · simp only [← hj,if_neg e,ite_self]
        exact if_neg hj
      _ = _ := by rw [Finset.sum_comm]; simp
  exact ⟨k,g,o,gm,cap,fun i j => by rw [← pieces,← pieces]; exact fair i j⟩

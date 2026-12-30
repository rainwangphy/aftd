import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapSegmentCounts
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# kneser_overlap_walk_local

Topic: combinatorics   Node: 795bbe76903d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Consider a finite family W of length N signed unit walks starting at zero, with returns at l≤r and positive heights possible only strictly between l and r. Include every walk preserving these zeros and the original values from N onward and weakly decreasing all exterior heights. Fix an absolute height history through t ending at z>0. Let C be walks sharing it and A the ones increasing in absolute value at the next step. Fix m>0 with t+m≤N and common height −c at t+m, for c natural. In the bridge case l≤t, t+m=r and c=0, twice m times |A| is at most |C|(m−z). In the exterior case t+m=l or r≤t, the inequality is reversed.
-/

open scoped Classical in
open Finset in
theorem kneser_overlap_walk_local {N l r t m : ℕ} (W : Finset (ℕ → ℤ)) (c z : ℕ)
    (bridge : Bool) (hl : l ≤ r) (hr : r ≤ N) (ht : t < N)
    (hm : 0 < m) (stop : t+m ≤ N)
    (loc : if bridge then l ≤ t ∧ t+m = r ∧ c = 0 else t+m = l ∨ r ≤ t)
    (hz : 0 < z)
    (walk : ∀ w ∈ W, w 0 = 0 ∧ w l = 0 ∧ w r = 0 ∧
      (∀ j < N, w (j+1) = w j + 1 ∨ w (j+1) = w j - 1) ∧
      (∀ j ≤ N, 0 < w j → l < j ∧ j < r))
    (complete : ∀ w ∈ W, ∀ v : ℕ → ℤ, v 0 = 0 → v l = 0 → v r = 0 →
      (∀ j ≥ N, v j = w j) →
      (∀ j < N, v (j+1) = v j + 1 ∨ v (j+1) = v j - 1) →
      (∀ j ≤ N, j ≤ l ∨ r ≤ j → v j ≤ w j) → v ∈ W)
    (x : ℕ → ℤ) (height : (x t).natAbs = z)
    (last : ∀ w ∈ W, w (t+m) = -(c : ℤ)) :
    let C := W.filter fun w => ∀ u ∈ range (t+1), (w u).natAbs = (x u).natAbs
    let A := C.filter fun w => (w t).natAbs < (w (t+1)).natAbs
    if bridge then
      2 * (m : ℤ) * A.card ≤ C.card * ((m : ℤ) - z)
    else
      C.card * ((m : ℤ) - z) ≤ 2 * (m : ℤ) * A.card := by
  classical
  intro C A
  let d (w : ℕ → ℤ) : ℤ := if bridge = true ∧ w t < 0 then -1 else 1
  let δ : ℤ := if bridge then z else (c : ℤ) - z
  have cmem (w) : w ∈ C ↔ w ∈ W ∧ ∀ u ∈ range (t+1), (w u).natAbs = (x u).natAbs := by
    simp only [C,mem_filter]
  have hw (w) (h : w ∈ C) : w ∈ W := ((cmem w).mp h).1
  have curr (w) (h : w ∈ C) : (w t).natAbs = z :=
    (((cmem w).mp h).2 t (mem_range.mpr (by omega))).trans height
  have sig (w) (_ : w ∈ C) : d w = 1 ∨ d w = -1 := by
    unfold d
    split <;> simp
  have dist (w) (h : w ∈ C) : d w * (w t - w (t+m)) = δ := by
    have := curr w h
    have neg := (walk w (hw w h)).2.2.2.2 t (by omega)
    rw [last w (hw w h)]
    cases e : bridge <;> simp only [e,Bool.false_eq_true,false_and,if_false,
      if_true,true_and,d,δ,one_mul] at loc ⊢
    · omega
    split <;> simp only [one_mul,neg_one_mul] <;> omega
  have ok (w) (h : w ∈ C) (j) (hj : j < m)
      (a : w (t+1) = w t + d w) (b : w (t+j+1) = w (t+j) - d w) :
      let v (i : ℕ) := if t < i ∧ i ≤ t+j then w i - 2*d w else w i
      v ∈ C ∧ d v = d w := by
    intro v
    have hj' : 0 < j := by
      have := sig w h
      by_contra! e
      rw [show j=0 by omega, Nat.add_zero] at b
      have aa : w t + d w = w t - d w := a.symm.trans b
      rcases sig w h with e|e <;> rw [e] at aa <;> omega
    have same (i) (hi : i ≤ t ∨ t+j < i) : v i = w i := by
      unfold v
      exact if_neg (by omega)
    obtain ⟨w0,wl,wr,ws,_⟩ := walk w (hw w h)
    have cmp : (l ≤ t ∨ t+j < l) ∧ (r ≤ t ∨ t+j < r) := by
      split at loc <;> omega
    have vw : v ∈ W := by
      refine complete w (hw w h) v ((same 0 (by omega)).trans w0)
        ((same l cmp.1).trans wl) ((same r cmp.2).trans wr)
        (fun i hi => same i (by omega)) ?_ ?_
      · intro i hi
        by_cases e : i = t
        · subst i
          rw [same t (by omega)]
          simp only [v,if_pos (show t < t+1 ∧ t+1 ≤ t+j by omega)]
          have := sig w h
          omega
        by_cases f : i = t+j
        · subst i
          rw [same (t+j+1) (by omega)]
          simp only [v,if_pos (show t < t+j ∧ t+j ≤ t+j by omega)]
          have := sig w h
          omega
        have := ws i hi
        unfold v
        split_ifs <;> omega
      · intro i hi side
        unfold v
        split
        · unfold d
          split
          · rename_i q
            rw [if_pos q.1] at loc
            omega
          omega
        exact le_rfl
    refine ⟨(cmem v).mpr ⟨vw,?_⟩,?_⟩
    · intro i hi
      rw [same i (Or.inl (Nat.le_of_lt_succ (mem_range.mp hi)))]
      exact ((cmem w).mp h).2 i hi
    · unfold d
      rw [same t (by omega)]
  have result := kneser_overlap_segment_counts C t m d δ sig
    (fun w h j hj => (walk w (hw w h)).2.2.2.1 _ (by omega)) dist ok
  let E := C.filter fun w => d w * w (t+1) < d w * w t
  change (C.card : ℤ) * (m+δ) ≤ 2*(m : ℤ)*E.card at result
  split
  · rename_i hb
    have dis (w) (h : w ∈ C) :
        (d w * w (t+1) < d w * w t) ↔ ¬(w t).natAbs < (w (t+1)).natAbs := by
      have step := (walk w (hw w h)).2.2.2.1 t ht
      have := curr w h
      simp only [d,hb,true_and]
      split <;> simp only [one_mul,neg_one_mul] <;> omega
    have cnt : A.card + E.card = C.card := by
      have ext : E = C.filter (fun w => ¬(w t).natAbs < (w (t+1)).natAbs) :=
        filter_congr dis
      rw [ext]
      exact card_filter_add_card_filter_not _
    have ce : (A.card : ℤ) + E.card = C.card := by exact_mod_cast cnt
    simp only [δ,hb,if_true] at result
    rw [← ce] at result ⊢
    linarith
  · rename_i hb
    have eq : E = A := by
      refine filter_congr fun w h => ?_
      have e := (walk w (hw w h)).2.2.2.2
      have f := e t (by omega)
      have g := e (t+1) ht
      simp only [if_neg hb] at loc
      simp only [d,hb,Bool.false_eq_true,false_and,if_false,one_mul]
      omega
    rw [eq] at result
    simp only [δ,if_neg hb] at result
    linarith [mul_nonneg (Int.natCast_nonneg C.card) (Int.natCast_nonneg c)]

import AFTD.Prelude

/-!
# kneser_overlap_cut_inverse

Topic: combinatorics   Node: 65b8cf188d25

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Integer scores bounded by M and decreasing along prescribed rank increments can be represented by counting missed ranks for M thresholds. Each threshold obeys the corresponding increment inequalities.
-/

open Finset in
theorem kneser_overlap_cut_inverse {ι : Type*} {M q : ℕ}
    (R : ι → ι → ℕ) (diag : ∀ z, R z z = 0)
    (p : ι → ℕ → ℕ) (bound : ∀ z j, j ≤ q → p z j ≤ M)
    (mono : ∀ z w j h, j+R z w ≤ h → h ≤ q → p w h ≤ p z j) :
    ∃ t : ℕ → ι → ℕ, (∀ i z, t i z ≤ q+1) ∧
      (∀ i z w, t i w ≤ t i z + R z w) ∧
      ∀ z j, j ≤ q → ((range M).filter fun i => j < t i z).card = p z j := by
  let S i z := insert (q+1) ((range (q+1)).filter fun j => p z j ≤ i)
  let t i z := (S i z).min' (insert_nonempty _ _)
  have cap (i z) : t i z ≤ q+1 := min'_le _ _ (mem_insert_self _ _)
  have enter (i z j) (hj : j ≤ q) (v : p z j ≤ i) : t i z ≤ j :=
    min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),v⟩))
  have hit (i z) (l : t i z ≤ q) : p z (t i z) ≤ i := by
    have v : t i z ∈ S i z := min'_mem _ _
    rcases mem_insert.mp v with v | v
    · omega
    exact (mem_filter.mp v).2
  refine ⟨t,cap,?_,?_⟩
  · intro i z w
    by_cases low : t i z + R z w ≤ q
    · exact enter i w _ low ((mono z w (t i z) _ le_rfl low).trans (hit i z (by omega)))
    exact (cap _ _).trans (by omega)
  · intro z j hj
    change j ≤ q at hj
    have eq : ((range M).filter fun i => j < t i z) = range (p z j) := by
      ext i
      simp only [mem_filter,mem_range]
      constructor
      · exact fun v => lt_of_not_ge fun l => v.2.not_ge (enter i z j hj l)
      intro l
      refine ⟨l.trans_le (bound z j hj),lt_of_not_ge fun f => ?_⟩
      have h := mono z z (t i z) j (by simpa [diag] using f) hj
      exact l.not_ge (h.trans (hit i z (f.trans hj)))
    rw [eq,card_range]

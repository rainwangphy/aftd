import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet

/-!
# op3412_count_le_paths

Topic: combinatorics   Node: 67728b9cefa4

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

For a positive size m, suppose each same-colour edge increases a rank a and a list of directed events contains the cross-colour edges in nondecreasing order of rank sum. Starting each vertex i with the singleton path of charge a(i), the total number of paths with m vertices after all events is at least the number of alternating transitive m-sets.
-/

private lemma op3412_path_preserved {n : ℕ}
    (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (l : List (Fin n × Fin n)) (x : Fin n) (k : ℕ) (X : Finset (Fin n))
    (h : ∃ z, (k, z, X) ∈ P x) :
    ∃ z, (k, z, X) ∈ l.foldl op3412_tick P x := by
  induction l generalizing P with
  | nil => exact h
  | cons e l ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨z, hz⟩ := h
    unfold op3412_tick
    split
    · exact ⟨z + 1, List.mem_map.mpr ⟨(k, z, X), hz, rfl⟩⟩
    split
    · exact ⟨z - 1, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(k, z, X), hz, rfl⟩))⟩
    exact ⟨z, hz⟩

private lemma op3412_path_rank {n : ℕ} (a : Fin n → ℕ) (u : ℕ → Fin n)
    (k : ℕ) (ha : ∀ i < k, a (u i) < a (u (i+2))) :
    ∀ i < k, a (u i) + a (u (i+1)) < a (u k) + a (u (k+1)) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hlast := ha k (by omega)
    have hs : a (u k) + a (u (k+1)) < a (u (k+1)) + a (u (k+2)) := by omega
    intro i hi
    by_cases he : i = k
    · subst i
      exact hs
    have h := ih (fun j hj => ha j (by omega)) i (by omega)
    exact h.trans hs

private lemma op3412_path_prefix {n : ℕ} (a : Fin n → ℕ) (u : ℕ → Fin n)
    (l : List (Fin n × Fin n)) (k : ℕ)
    (hs : l.Pairwise (fun e f => a e.1 + a e.2 ≤ a f.1 + a f.2))
    (he : ∀ i < k, (u i, u (i+1)) ∈ l)
    (hne : ∀ i < k, u i ≠ u (i+1))
    (ha : ∀ i, i+1 < k → a (u i) < a (u (i+2))) :
    ∃ z, (k+1, z, (Finset.range (k+1)).image u) ∈
      l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})]) (u k) := by
  induction k generalizing l with
  | zero =>
    apply op3412_path_preserved
    exact ⟨a (u 0), by simp⟩
  | succ k ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (he k (by omega))
    rw [List.pairwise_append] at hs
    have hpre : ∀ i < k, (u i, u (i+1)) ∈ p := by
      intro i hi
      have hlt := op3412_path_rank a u k (fun j hj => ha j (by omega)) i hi
      have hm := he i (by omega)
      rw [List.mem_append, List.mem_cons] at hm
      rcases hm with h | h | h
      · exact h
      · exact (hlt.ne (congrArg (fun e : Fin n × Fin n => a e.1 + a e.2) h)).elim
      · exact (hlt.not_ge ((List.pairwise_cons.mp hs.2.1).1 _ h)).elim
    obtain ⟨z, hz⟩ := ih p hs.1 hpre (fun i hi => hne i (by omega))
      (fun i hi => ha i (by omega))
    rw [List.foldl_append, List.foldl_cons]
    apply op3412_path_preserved
    refine ⟨z, ?_⟩
    simp only [op3412_tick, if_neg (hne k (by omega)).symm, if_true]
    refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, hz, ?_⟩))
    rw [Finset.range_add_one (n := k+1), Finset.image_insert]

theorem op3412_count_le_paths {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (c : Fin n → Bool) (a : Fin n → ℕ)
    (l : List (Fin n × Fin n))
    (ha : ∀ x y, c x = c y → T.Adj x y → a x < a y)
    (he : ∀ x y, T.Adj x y → c x ≠ c y → (x,y) ∈ l)
    (hs : l.Pairwise (fun e f => a e.1 + a e.2 ≤ a f.1 + a f.2)) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    alternating_transitive_count T c m ≤ ∑ i, ((P i).filter (fun p => decide (p.1 = m))).length := by
  classical
  intro P
  let paths (i : Fin n) := (P i).filter (fun p => decide (p.1 = m))
  let sets (i : Fin n) := ((paths i).map (fun p => p.2.2)).toFinset
  have bound : (Finset.univ.biUnion sets).card ≤ ∑ i, (paths i).length := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [sets, List.length_map] using
      List.toFinset_card_le ((paths i).map (fun p => p.2.2))
  refine le_trans ?_ bound
  unfold alternating_transitive_count
  apply Finset.card_le_card
  intro X hX
  obtain ⟨_, f, _, hf, ht, hc⟩ := (Finset.mem_filter.mp hX).2
  let u (i : ℕ) := if hi : i < m then f ⟨i, hi⟩ else f ⟨0, by omega⟩
  have hu (i : ℕ) (hi : i < m) : u i = f ⟨i, hi⟩ := dif_pos hi
  have hed (i j : ℕ) (hij : i < j) (hj : j < m) : T.Adj (u i) (u j) := by
    rw [hu i (by omega), hu j hj]
    exact ht _ _ (Fin.mk_lt_mk.mpr hij)
  have hcol (i : ℕ) (hi : i+1 < m) : c (u i) ≠ c (u (i+1)) := by
    rw [hu i (by omega), hu _ hi]
    exact hc i hi
  have htwo : ∀ r s t : Bool, r ≠ s → s ≠ t → r = t := by decide
  obtain ⟨z, hz⟩ := op3412_path_prefix a u l (m-1) hs
    (fun i hi => he _ _ (hed i (i+1) (by omega) (by omega)) (hcol i (by omega)))
    (fun i hi e => hcol i (by omega) (congrArg c e))
    (fun i hi => ha _ _
      (htwo _ _ _ (hcol i (by omega)) (hcol (i+1) (by omega)))
      (hed i (i+2) (by omega) (by omega)))
  have him : (Finset.range m).image u = X := by
    rw [← hf]
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, (hu i hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, hu _ i.isLt⟩
  rw [Nat.sub_add_cancel hm, him] at hz
  refine Finset.mem_biUnion.mpr ⟨u (m-1), Finset.mem_univ _, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(m, z, X), List.mem_filter.mpr ⟨hz, decide_eq_true rfl⟩, rfl⟩)

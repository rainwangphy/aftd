import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Schedule
import AFTD.Kb.Tcs.Op3412RankDominationAt
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# op3412_rank_domination_of_paths

Topic: combinatorics   Node: 0e16ee765ac6

Provenance: helper lemma. Sufficient path-family criterion for the OP-3412 comparison op3412_rank_domination in the campaign for arXiv:2612.14000 Question 9.2(b).

Let T be a two-coloured tournament and m positive. Suppose there is a family s of at least as many distinct sets as there are alternating transitive m-sets. Each member of s is the vertex set of an alternating directed path of m vertices, with a common rank increasing at every two-step jump. Then the rank domination condition holds. The ranks need not be injective and there is no condition on nonconsecutive arcs of these paths.
-/

private lemma op3412_covered_preserved {n : ℕ}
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

private lemma op3412_covered_rank {n : ℕ} (a : Fin n → ℕ) (u : ℕ → Fin n)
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

private lemma op3412_covered_prefix {n : ℕ} (a : Fin n → ℕ) (u : ℕ → Fin n)
    (l : List (Fin n × Fin n)) (k : ℕ)
    (hs : l.Pairwise (fun e f => a e.1 + a e.2 ≤ a f.1 + a f.2))
    (he : ∀ i < k, (u i, u (i+1)) ∈ l)
    (hne : ∀ i < k, u i ≠ u (i+1))
    (ha : ∀ i, i+1 < k → a (u i) < a (u (i+2))) :
    ∃ z, (k+1, z, (Finset.range (k+1)).image u) ∈
      l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})]) (u k) := by
  induction k generalizing l with
  | zero =>
    apply op3412_covered_preserved
    exact ⟨a (u 0), by simp⟩
  | succ k ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (he k (by omega))
    rw [List.pairwise_append] at hs
    have hpre : ∀ i < k, (u i, u (i+1)) ∈ p := by
      intro i hi
      have hlt := op3412_covered_rank a u k (fun j hj => ha j (by omega)) i hi
      have hm := he i (by omega)
      rw [List.mem_append, List.mem_cons] at hm
      rcases hm with h | h | h
      · exact h
      · exact (hlt.ne (congrArg (fun e : Fin n × Fin n => a e.1 + a e.2) h)).elim
      · exact (hlt.not_ge ((List.pairwise_cons.mp hs.2.1).1 _ h)).elim
    obtain ⟨z, hz⟩ := ih p hs.1 hpre (fun i hi => hne i (by omega))
      (fun i hi => ha i (by omega))
    rw [List.foldl_append, List.foldl_cons]
    apply op3412_covered_preserved
    refine ⟨z, ?_⟩
    simp only [op3412_tick, if_neg (hne k (by omega)).symm, if_true]
    refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, hz, ?_⟩))
    rw [Finset.range_add_one (n := k+1), Finset.image_insert]

theorem op3412_rank_domination_of_paths {n m : ℕ} (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)
    (r : Fin n → ℕ) (s : Finset (Finset (Fin n)))
    (hsize : alternating_transitive_count T c m ≤ s.card)
    (hpaths : ∀ X ∈ s, ∃ u : ℕ → Fin n, (Finset.range m).image u = X ∧
      (∀ i, i+1 < m → T.Adj (u i) (u (i+1)) ∧ c (u i) ≠ c (u (i+1))) ∧
      (∀ i, i+2 < m → r (u i) < r (u (i+2)))) :
    op3412_rank_domination_at m T c := by
  classical
  let d : Fin n → ℕ := fun x => (n+1)*r x + x.val
  have inc (x y : Fin n) (h : r x < r y) : d x < d y := by
    have hh := Nat.mul_le_mul_left (n+1) (show r x + 1 ≤ r y from h)
    rw [Nat.mul_add, Nat.mul_one] at hh
    unfold d
    omega
  have inj : Function.Injective d := by
    intro x y h
    rcases lt_trichotomy (r x) (r y) with h'|h'|h'
    · exact ((inc x y h').ne h).elim
    · unfold d at h
      rw [h'] at h
      exact Fin.ext (Nat.add_left_cancel h)
    · exact ((inc y x h').ne h.symm).elim
  let U : Digraph (Fin n) := ⟨fun x y => if c x = c y then d x < d y else T.Adj x y⟩
  have hu : digraph_is_tournament U := by
    refine ⟨fun x => ?_, fun x y h => ?_⟩
    · simp [U]
    · by_cases hc : c x = c y
      · have hne : d x ≠ d y := fun he => h (inj he)
        simp only [U, if_pos hc, if_pos hc.symm]
        omega
      · simpa [U, hc, Ne.symm hc] using ht.2 x y h
  obtain ⟨a,l,ha,he,hs,hl,hdeg,hb⟩ := op3412_schedule U hu c d
    (fun x y h h' => by simpa [U,h] using h')
  have he' (x y : Fin n) (h : T.Adj x y) (hc : c x ≠ c y) : (x,y) ∈ l :=
    he x y (by simpa [U,hc] using h) hc
  have exactEdges (x y : Fin n) : (x,y) ∈ l ↔ T.Adj x y ∧ c x ≠ c y := by
    refine ⟨fun hxy => ?_, fun h => he' x y h.1 h.2⟩
    let e (z : Fin n) := if T.Adj x z then (x,z) else (z,x)
    let V := Finset.univ.filter (fun z => c z ≠ c x)
    let L := l.filter (fun p => decide (p.1 = x ∨ p.2 = x))
    have hei : Function.Injective e := by
      intro z w h
      unfold e at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind
    have hsubl : V.image e ⊆ L.toFinset := by
      intro p hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      have hc := (Finset.mem_filter.mp hz).2
      rw [List.mem_toFinset, List.mem_filter]
      unfold e
      split
      · exact ⟨he' x z (by assumption) (Ne.symm hc), by simp⟩
      · have hne : z ≠ x := fun h => hc (congrArg c h)
        exact ⟨he' z x ((ht.2 z x hne).mpr (by assumption)) hc, by simp⟩
    have hEq : V.image e = L.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsubl ?_
      rw [Finset.card_image_of_injective _ hei]
      exact (List.toFinset_card_le L).trans (hdeg x).le
    have hx : (x,y) ∈ V.image e := by
      rw [hEq, List.mem_toFinset, List.mem_filter]
      exact ⟨hxy, by simp⟩
    obtain ⟨z,hz,hze⟩ := Finset.mem_image.mp hx
    have hc := (Finset.mem_filter.mp hz).2
    unfold e at hze
    split at hze
    · have hz' := (Prod.mk.inj hze).2
      subst y
      exact ⟨by assumption, Ne.symm hc⟩
    · exact (hc (congrArg c (Prod.mk.inj hze).1)).elim
  refine ⟨a,l,hb,exactEdges,hs,hl,hdeg,?_⟩
  intro P
  let paths (i : Fin n) := (P i).filter (fun p => decide (p.1 = m))
  let sets (i : Fin n) := ((paths i).map (fun p => p.2.2)).toFinset
  have bound : (Finset.univ.biUnion sets).card ≤ ∑ i, (paths i).length := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [sets, List.length_map] using
      List.toFinset_card_le ((paths i).map (fun p => p.2.2))
  refine le_trans hsize (le_trans (Finset.card_le_card ?_) bound)
  intro X hX
  obtain ⟨u,him,hadj,hr⟩ := hpaths X hX
  have htwo : ∀ r s t : Bool, r ≠ s → s ≠ t → r = t := by decide
  obtain ⟨z,hz⟩ := op3412_covered_prefix a u l (m-1) hs
    (fun i hi => he' _ _ (hadj i (by omega)).1 (hadj i (by omega)).2)
    (fun i hi e => (hadj i (by omega)).2 (congrArg c e))
    (fun i hi => by
      have heq := htwo _ _ _ (hadj i (by omega)).2 (hadj (i+1) (by omega)).2
      apply ha _ _ heq
      simpa [U,heq] using inc _ _ (hr i (by omega)))
  rw [Nat.sub_add_cancel hm, him] at hz
  refine Finset.mem_biUnion.mpr ⟨u (m-1), Finset.mem_univ _, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(m, z, X), List.mem_filter.mpr ⟨hz, decide_eq_true rfl⟩, rfl⟩)

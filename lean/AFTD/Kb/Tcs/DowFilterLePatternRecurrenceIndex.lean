import AFTD.Prelude
import AFTD.Kb.Tcs.DowIsDow
import AFTD.Kb.Tcs.DowPatternRecurrenceIndex
import AFTD.Kb.Tcs.DowReduction
import AFTD.Kb.Tcs.DowPatternOccurrence
import AFTD.Kb.Tcs.DowPatternOccurrenceReduce
import AFTD.Kb.Tcs.DowIsReductionSequence

/-!
# dow_filter_le_pattern_recurrence_index

Topic: combinatorics   Node: 6dde55f5023c

Provenance: formalization of a published result. Source: arXiv:2612.00880 Lemma 3.2

For any double occurrence word w and any symbol x, deleting both occurrences of x from w yields a word whose pattern recurrence index is at most PI(w).
-/

lemma dow_filter_le_pattern_recurrence_index_exists_split_of_count_ge_two {α : Type*} [DecidableEq α] {y : α} {w : List α}
    (h : 2 ≤ w.count y) :
    ∃ u v z : List α, w = u ++ [y] ++ v ++ [y] ++ z := by
  induction' w with a l ih
  · simp at h
  · by_cases ha : a = y
    · subst ha
      have h1 : 0 < l.count a := by
        rw [List.count_cons_self] at h
        omega
      have hmem : a ∈ l := List.count_pos_iff.mp h1
      obtain ⟨v, z, rfl⟩ := List.mem_iff_append.mp hmem
      refine ⟨[], v, z, ?_⟩
      simp
    · have h1 : 2 ≤ l.count y := by
        rw [List.count_cons_of_ne ha] at h
        exact h
      obtain ⟨u, v, z, rfl⟩ := ih h1
      refine ⟨a :: u, v, z, ?_⟩
      simp

lemma dow_filter_le_pattern_recurrence_index_count_split {α : Type*} [DecidableEq α] (u v z : List α) (y b : α) :
    (u ++ [y] ++ v ++ [y] ++ z).count b = (u ++ v ++ z).count b + (if b = y then 2 else 0) := by
  simp only [List.count_append, List.count_singleton]
  by_cases h : b = y
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  · have : (y == b) = false := beq_false_of_ne (Ne.symm h)
    simp [this, h]

lemma dow_filter_le_pattern_recurrence_index_length_split {α : Type*} (u v z : List α) (y : α) :
    (u ++ [y] ++ v ++ [y] ++ z).length = (u ++ v ++ z).length + 2 := by
  simp only [List.length_append, List.length_singleton]
  omega

lemma dow_filter_le_pattern_recurrence_index_reduction_cons {α : Type*} (w w' : List α) (seq : List (List α))
    (hred : dow_reduction w w') (hseq : dow_is_reduction_sequence w' seq) :
    dow_is_reduction_sequence w (w :: seq) := by
  rcases hseq with ⟨hhead, hlast, hchain⟩
  refine ⟨rfl, ?_, ?_⟩
  · cases seq with
    | nil => simp at hhead
    | cons s rest => exact hlast
  · cases seq with
    | nil => simp at hhead
    | cons s rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.IsChain.cons_cons hred hchain

lemma dow_filter_le_pattern_recurrence_index_exists_reduction_sequence {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (w : List α), w.length = n → dow_is_dow w → ∃ seq, dow_is_reduction_sequence w seq := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro w hlen hw
  cases w with
  | nil =>
    refine ⟨[[]], rfl, rfl, List.IsChain.singleton []⟩
  | cons y l =>
    have hy : y ∈ y :: l := List.mem_cons_self
    have hcount : (y :: l).count y = 2 := hw y hy
    obtain ⟨u, v, z, hw_split⟩ := dow_filter_le_pattern_recurrence_index_exists_split_of_count_ge_two (by omega : 2 ≤ (y :: l).count y)
    have hred : dow_reduction (y :: l) (u ++ v ++ z) := by
      refine ⟨⟨u, [y], v, [y], z, by simp, Or.inl rfl, ?_⟩, rfl⟩
      exact hw_split
    have hw' : dow_is_dow (u ++ v ++ z) := by
      intro b hb
      have hpos : 0 < (u ++ v ++ z).count b := List.count_pos_iff.mpr hb
      have hbw : b ∈ y :: l := by
        rw [hw_split]
        have : b ∈ u ++ [y] ++ v ++ [y] ++ z := by
          simp only [List.mem_append] at hb ⊢
          rcases hb with (h | h) | h
          · left; left; left; left; exact h
          · left; left; right; exact h
          · right; exact h
        exact this
      have hcount_b := hw b hbw
      have hcs := dow_filter_le_pattern_recurrence_index_count_split u v z y b
      rw [← hw_split] at hcs
      split_ifs at hcs with heq
      · omega
      · omega
    have hlen' : (u ++ v ++ z).length < n := by
      have hls := dow_filter_le_pattern_recurrence_index_length_split u v z y
      rw [← hw_split, hlen] at hls
      omega
    obtain ⟨seq', hseq'⟩ := ih (u ++ v ++ z).length hlen' (u ++ v ++ z) rfl hw'
    exact ⟨(y :: l) :: seq', dow_filter_le_pattern_recurrence_index_reduction_cons (y :: l) (u ++ v ++ z) seq' hred hseq'⟩

theorem dow_filter_le_pattern_recurrence_index_test_reduction_filter {α : Type*} [DecidableEq α] (w w' : List α)
    (h : dow_reduction w w') (x : α) :
    dow_reduction (w.filter (· ≠ x)) (w'.filter (· ≠ x)) ∨
    w.filter (· ≠ x) = w'.filter (· ≠ x) := by
  obtain ⟨occ, rfl⟩ := h
  have hw_filter : w.filter (· ≠ x) =
      occ.u.filter (· ≠ x) ++ occ.p.filter (· ≠ x) ++ occ.v.filter (· ≠ x) ++
      occ.q.filter (· ≠ x) ++ occ.z.filter (· ≠ x) := by
    have h1 := congrArg (List.filter (· ≠ x)) occ.hw
    rw [h1]
    simp only [List.filter_append]
  have hreduce_filter : (dow_pattern_occurrence_reduce occ).filter (· ≠ x) =
      occ.u.filter (· ≠ x) ++ occ.v.filter (· ≠ x) ++ occ.z.filter (· ≠ x) := by
    dsimp [dow_pattern_occurrence_reduce]
    simp only [List.filter_append]
  by_cases hp' : occ.p.filter (· ≠ x) = []
  · right
    have hq' : occ.q.filter (· ≠ x) = [] := by
      rcases occ.hq with hq | hq
      · rw [hq, hp']
      · rw [hq, List.filter_reverse, hp', List.reverse_nil]
    rw [hw_filter, hreduce_filter, hp', hq']
    simp
  · left
    have hq' : occ.q.filter (· ≠ x) = occ.p.filter (· ≠ x) ∨
        occ.q.filter (· ≠ x) = (occ.p.filter (· ≠ x)).reverse := by
      rcases occ.hq with hq | hq
      · left; rw [hq]
      · right; rw [hq, List.filter_reverse]
    exact ⟨⟨occ.u.filter (· ≠ x), occ.p.filter (· ≠ x), occ.v.filter (· ≠ x),
            occ.q.filter (· ≠ x), occ.z.filter (· ≠ x), hp', hq', hw_filter⟩,
           hreduce_filter.symm⟩

lemma dow_filter_le_pattern_recurrence_index_reduction_sequence_filter {α : Type*} [DecidableEq α] (x : α) :
    ∀ (seq : List (List α)) (w : List α),
    seq.head? = some w → seq.getLast? = some [] → List.IsChain dow_reduction seq →
    ∃ seq', seq'.head? = some (w.filter (· ≠ x)) ∧ seq'.getLast? = some [] ∧
      List.IsChain dow_reduction seq' ∧ seq'.length ≤ seq.length
  | [], w, hhead, _, _ => by simp at hhead
  | [a], w, hhead, hlast, _ => by
    simp only [List.head?_singleton, Option.some.injEq] at hhead
    subst hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    refine ⟨[[]], by simp, by simp, List.IsChain.singleton [], by simp⟩
  | a :: b :: rest, w, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hchain_tail : List.IsChain dow_reduction (b :: rest) := by
      cases hchain with
      | cons_cons h1 h2 => exact h2
    have hred : dow_reduction a b := by
      cases hchain with
      | cons_cons h1 h2 => exact h1
    have hlast_tail : (b :: rest).getLast? = some [] := by
      have : (a :: b :: rest).getLast? = (b :: rest).getLast? := by rfl
      rw [← this]
      exact hlast
    obtain ⟨seq1, hhead1, hlast1, hchain1, hlen1⟩ :=
      dow_filter_le_pattern_recurrence_index_reduction_sequence_filter x (b :: rest) b rfl hlast_tail hchain_tail
    rcases dow_filter_le_pattern_recurrence_index_test_reduction_filter a b hred x with hred' | heq'
    · refine ⟨a.filter (· ≠ x) :: seq1, rfl, ?_, ?_, ?_⟩
      · cases seq1 with
        | nil => simp at hhead1
        | cons s rest1 =>
          have : (a.filter (· ≠ x) :: s :: rest1).getLast? = (s :: rest1).getLast? := by rfl
          rw [this]
          exact hlast1
      · cases seq1 with
        | nil => simp at hhead1
        | cons s rest1 =>
          simp only [List.head?_cons, Option.some.injEq] at hhead1
          subst hhead1
          exact List.IsChain.cons_cons hred' hchain1
      · exact Nat.succ_le_succ hlen1
    · refine ⟨seq1, ?_, hlast1, hchain1, ?_⟩
      · rw [heq', hhead1]
      · exact le_trans hlen1 (Nat.le_succ _)

/-- Deleting both occurrences of a symbol cannot increase the pattern recurrence index. -/
theorem dow_filter_le_pattern_recurrence_index {α : Type*} [DecidableEq α] (w : List α) (hw : dow_is_dow w) (x : α) : dow_pattern_recurrence_index (w.filter (· ≠ x)) ≤ dow_pattern_recurrence_index w := by
  have hex : ∃ seq, dow_is_reduction_sequence w seq :=
    dow_filter_le_pattern_recurrence_index_exists_reduction_sequence w.length w rfl hw
  obtain ⟨seq0, hseq0⟩ := hex
  have hne : { t : ℕ | ∃ seq : List (List α), dow_is_reduction_sequence w seq ∧ seq.length - 1 = t }.Nonempty :=
    ⟨seq0.length - 1, seq0, hseq0, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨seq, hseq, hlen⟩ := hmem
  obtain ⟨seq', hhead', hlast', hchain', hlen'⟩ :=
    dow_filter_le_pattern_recurrence_index_reduction_sequence_filter x seq w hseq.1 hseq.2.1 hseq.2.2
  have hseq' : dow_is_reduction_sequence (w.filter (· ≠ x)) seq' :=
    ⟨hhead', hlast', hchain'⟩
  have hmem' : seq'.length - 1 ∈ { t : ℕ | ∃ s : List (List α), dow_is_reduction_sequence (w.filter (· ≠ x)) s ∧ s.length - 1 = t } :=
    ⟨seq', hseq', rfl⟩
  have hle := Nat.sInf_le hmem'
  change dow_pattern_recurrence_index (w.filter (· ≠ x)) ≤ dow_pattern_recurrence_index w
  dsimp [dow_pattern_recurrence_index]
  rw [← hlen]
  exact le_trans hle (Nat.sub_le_sub_right hlen' 1)

import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ProgressBaseCover

/-!
# op_3013_progress_safety_cover

Topic: automata   Node: 383df8e1cf3b

Provenance: helper lemma. Helper for OP-3013 adapting arXiv:2612.05989 Appendix D.1.3 to natural counters, with arbitrary forward jumps.

If every unit letter at state i<n can cross to at least i+1 from an earlier state, at most n regular languages of index at most n+1 contain every word ending at or below n and jointly exclude all words longer than n whose first n transitions are unit steps.
-/

namespace GateWidth

variable {α : Type}

/-- Delete the state i, rerouting arrivals there to k. The states from k
through i−1 form a cycle with an exit at k. Labels at least i correspond
to original states one place farther along the chain. -/
private def safetyStep (f : ℕ → α → ℕ) (n i k q : ℕ) (a : α) : ℕ :=
  min n (if q < k then
      if f q a < i then f q a else if f q a = i then k else i
    else if q < i then
      if q = k ∧ i+1 ≤ f k a then i else if q+1 < i then q+1 else k
    else q+1)

private def safetyRel (i k q r : ℕ) : Prop :=
  (q < k → q = r) ∧ (q = k → q = r ∨ i ≤ r) ∧
  (k < q → q < i → q ≤ r) ∧ (i ≤ q → q < r)

private lemma safety_step_rel (f : ℕ → α → ℕ) (n i k q r : ℕ) (a : α)
    (hf : ∀ b c, b+1 ≤ f b c) (hi : i < n) (hk : k < i)
    (h : safetyRel i k q r) : safetyRel i k (safetyStep f n i k q a) (f r a) := by
  have hg := hf r a
  unfold safetyRel at h ⊢
  by_cases hq : q < k
  · have he := h.1 hq
    subst r
    rw [safetyStep, if_pos hq]
    split_ifs <;> omega
  by_cases he : q = k
  · subst q
    rw [safetyStep, if_neg (lt_irrefl k), if_pos hk]
    rcases h.2.1 rfl with hr | hr
    · subst r
      split_ifs <;> omega
    · split_ifs <;> omega
  rcases lt_or_ge q i with hqi | hqi
  · have hqr := h.2.2.1 (by omega) hqi
    rw [safetyStep, if_neg hq, if_pos hqi, if_neg (by omega)]
    split_ifs <;> omega
  · have hqr := h.2.2.2 hqi
    rw [safetyStep, if_neg hq, if_neg (not_lt.mpr hqi)]
    omega

private lemma safety_tracks (f : ℕ → α → ℕ) (n i k : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n) (hk : k < i) (w : List α) :
    safetyRel i k (w.foldl (safetyStep f n i k) 0) (w.foldl f 0) := by
  induction w using List.reverseRecOn with
  | nil =>
    change safetyRel i k 0 0
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl, fun _ _ => le_rfl, fun h => by omega⟩
  | append_singleton w a ih =>
    rw [List.foldl_append, List.foldl_append]
    exact safety_step_rel f n i k _ _ a hf hi hk ih

private lemma safety_lead (f : ℕ → α → ℕ) (n i k : ℕ)
    (hi : i < n) (hk : k < i) (w : List α) (hl : n < w.length)
    (hw : ∀ (p : ℕ) (hp : p < w.length), p < n → f p w[p] = p+1) :
    (w.take i).foldl (safetyStep f n i k) 0 = k := by
  have lead (j : ℕ) (hj : j ≤ i) :
      (w.take j).foldl (safetyStep f n i k) 0 = if j = i then k else j := by
    induction j with
    | zero => simp [show 0 ≠ i by omega]
    | succ j ih =>
      have hp : j < w.length := by omega
      have hstep := hw j hp (by omega)
      have hblock : ¬ (j = k ∧ i+1 ≤ f k w[j]) := by
        rintro ⟨he, hle⟩
        rw [← he] at hle
        omega
      rw [List.take_succ_eq_append_getElem hp, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih (by omega), if_neg (show j ≠ i by omega)]
      rw [safetyStep]
      split_ifs <;> omega
  simpa using lead i le_rfl

private lemma safety_after (f : ℕ → α → ℕ) (n i k q : ℕ)
    (hi : i < n) (hk : k < i) (hq : i ≤ q) (w : List α) :
    min n (q + w.length) ≤ w.foldl (safetyStep f n i k) q := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have e : safetyStep f n i k q a = min n (q+1) := by
      rw [safetyStep, if_neg (by omega), if_neg (by omega)]
    rw [List.foldl_cons, List.length_cons, e]
    have ht := ih (min n (q+1)) (by omega)
    omega

end GateWidth

theorem op_3013_progress_safety_cover {α : Type} (f : ℕ → α → ℕ) (n i : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n)
    (hc : ∀ a, f i a = i+1 → ∃ k < i, i+1 ≤ f k a) :
    ∃ S : Finset (Language α), S.card ≤ n ∧
      (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
        ∀ w : List α, w.foldl f 0 ≤ n → w ∈ K) ∧
      ∀ w : List α, n < w.length →
        (∀ (p : ℕ) (hp : p < w.length), p < n → f p w[p] = p+1) →
        ∃ K ∈ S, w ∉ K := by
  classical
  let C : ℕ → Language α := fun k =>
    {w : List α | w.foldl (GateWidth.safetyStep f n i k) 0 < n}
  refine ⟨(Finset.range i).image C, ?_, ?_, ?_⟩
  · have h : ((Finset.range i).image C).card ≤ i := by
      simpa only [Finset.card_range] using (Finset.card_image_le
        (s := Finset.range i) (f := C))
    exact h.trans hi.le
  · intro K hK
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hK
    have hk' := Finset.mem_range.mp hk
    have hs := GateWidth.small (GateWidth.safetyStep f n i k) {q | q < n} n
      (fun _ _ _ => min_le_left _ _)
    refine ⟨hs.1, hs.2, ?_⟩
    intro w hw
    change w.foldl (GateWidth.safetyStep f n i k) 0 < n
    have ht := GateWidth.safety_tracks f n i k hf hi hk' w
    by_contra! h
    have := ht.2.2.2 (hi.le.trans h)
    omega
  · intro w hl hw
    have hp : i < w.length := by omega
    obtain ⟨k, hk, hka⟩ := hc w[i] (hw i hp hi)
    refine ⟨C k, Finset.mem_image_of_mem C (Finset.mem_range.mpr hk), ?_⟩
    change ¬ w.foldl (GateWidth.safetyStep f n i k) 0 < n
    have he : GateWidth.safetyStep f n i k k w[i] = i := by
      rw [GateWidth.safetyStep, if_neg (lt_irrefl k), if_pos hk,
        if_pos (And.intro rfl hka), min_eq_right hi.le]
    have h := GateWidth.safety_after f n i k i hi hk le_rfl (w.drop (i+1))
    rw [List.length_drop] at h
    rw [← List.take_append_drop i w, List.drop_eq_getElem_cons hp,
      List.foldl_append, GateWidth.safety_lead f n i k hi hk w hl hw,
      List.foldl_cons, he]
    omega

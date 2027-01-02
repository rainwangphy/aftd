import AFTD.Prelude
import AFTD.Kb.Tcs.IsDeletionFeasible

/-!
# is_deletion_feasible_mono

Topic: information   Node: f9a4d31646d5

Provenance: original. Related work: scout/2612-50645-intersection-sizes-of-binary-deletion-balls-settling-a-conj.md:213

If an integer $M$ is $(q_1, t)$-deletion-feasible and $q_1 \le q_2$, then $M$ is also $(q_2, t)$-deletion-feasible.
-/

lemma is_deletion_feasible_mono_exists_of_sublist_map {α β : Type*} (f : α → β)
    {l : List α} {w : List β} (h : w.Sublist (l.map f)) :
    ∃ w' : List α, w'.map f = w ∧ w'.Sublist l := by
  induction l generalizing w with
  | nil =>
    simp only [List.map_nil, List.sublist_nil] at h
    subst h
    exact ⟨[], rfl, List.Sublist.slnil⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sublist_cons_iff] at h
    rcases h with h | ⟨r, rfl, hr⟩
    · obtain ⟨w', hw'1, hw'2⟩ := ih h
      exact ⟨w', hw'1, List.Sublist.cons a hw'2⟩
    · obtain ⟨w', hw'1, hw'2⟩ := ih hr
      exact ⟨a :: w', by simp [hw'1], List.Sublist.cons_cons a hw'2⟩

lemma is_deletion_feasible_mono_sublist_of_map_sublist_map {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {l₁ l₂ : List α} (h : (l₁.map f).Sublist (l₂.map f)) :
    l₁.Sublist l₂ := by
  obtain ⟨w', hw'1, hw'2⟩ := is_deletion_feasible_mono_exists_of_sublist_map f h
  have : w' = l₁ := List.map_injective_iff.mpr hf hw'1
  subst this
  exact hw'2

/-- If an integer M is (q₁, t)-deletion-feasible and q₁ ≤ q₂, then M is (q₂, t)-deletion-feasible. -/
theorem is_deletion_feasible_mono (q₁ q₂ t M : ℕ) (hq : q₁ ≤ q₂)
    (h : is_deletion_feasible q₁ t M) : is_deletion_feasible q₂ t M := by
  unfold is_deletion_feasible at h ⊢
  rcases h with ⟨hM, n, htn, u, v, hu_len, hv_len, h_dist, h_card⟩
  refine ⟨hM, n, htn, u.map (Fin.castLE hq), v.map (Fin.castLE hq), ?_, ?_, ?_, ?_⟩
  · simp [hu_len]
  · simp [hv_len]
  · intro w' hw'u hw'v
    obtain ⟨w, rfl, hw_u⟩ := is_deletion_feasible_mono_exists_of_sublist_map (Fin.castLE hq) hw'u
    have hw_v : w.Sublist v :=
      is_deletion_feasible_mono_sublist_of_map_sublist_map (Fin.castLE_injective hq) hw'v
    have hlen := h_dist w hw_u hw_v
    simpa using hlen
  · have hf_inj : Function.Injective (Fin.castLE hq) := Fin.castLE_injective hq
    have h_map_inj : Function.Injective (List.map (Fin.castLE hq)) :=
      List.map_injective_iff.mpr hf_inj
    have hcard_eq :
        (((u.map (Fin.castLE hq)).sublistsLen (n - t)).toFinset ∩
         ((v.map (Fin.castLE hq)).sublistsLen (n - t)).toFinset).card =
        ((u.sublistsLen (n - t)).toFinset ∩ (v.sublistsLen (n - t)).toFinset).card := by
      apply Eq.symm
      apply Finset.card_bij (fun w _ => w.map (Fin.castLE hq))
      · intro w hw
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_sublistsLen] at hw ⊢
        rcases hw with ⟨⟨hw_u, hw_len⟩, ⟨hw_v, _⟩⟩
        refine ⟨⟨hw_u.map _, by simp [hw_len]⟩, ⟨hw_v.map _, by simp [hw_len]⟩⟩
      · intro w₁ _ w₂ _ heq
        exact h_map_inj heq
      · intro w' hw'
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_sublistsLen] at hw'
        rcases hw' with ⟨⟨hw'u, hw'len⟩, ⟨hw'v, _⟩⟩
        obtain ⟨w, rfl, hw_u⟩ := is_deletion_feasible_mono_exists_of_sublist_map (Fin.castLE hq) hw'u
        have hw_v : w.Sublist v :=
          is_deletion_feasible_mono_sublist_of_map_sublist_map hf_inj hw'v
        have hw_len : w.length = n - t := by simpa using hw'len
        refine ⟨w, ?_, rfl⟩
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_sublistsLen]
        exact ⟨⟨hw_u, hw_len⟩, ⟨hw_v, hw_len⟩⟩
    rw [hcard_eq, h_card]

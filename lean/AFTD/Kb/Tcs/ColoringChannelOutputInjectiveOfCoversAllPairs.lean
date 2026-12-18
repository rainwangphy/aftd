import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringCoversAllPairs
import AFTD.Kb.Tcs.ColoringProfileOutput

/-!
# coloring_channel_output_injective_of_covers_all_pairs

Topic: information   Node: 89135d4bd109

Provenance: helper lemma. arXiv:2612.27023 Theorem III.3 proof

Given a type α with decidable equality and a list calI of finite subsets of α such that calI covers all pairs of distinct symbols (coloring_covers_all_pairs calI), the map sending each function x : Fin n → α to coloring_profile_output calI (List.ofFn x) is injective for all n : ℕ.
-/

private lemma coloring_channel_output_injective_of_covers_all_pairs_aux
    {α : Type*} [DecidableEq α] (calI : List (Finset α))
    (hcov : coloring_covers_all_pairs calI) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      List.map (fun (I : Finset α) => List.filter (fun x => decide (x ∈ I)) l₁) calI =
      List.map (fun (I : Finset α) => List.filter (fun x => decide (x ∈ I)) l₂) calI →
      l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hlen _
      cases l₂ with
      | nil => rfl
      | cons b v => simp at hlen
  | cons a u ih =>
      intro l₂ hlen hmap
      cases l₂ with
      | nil => simp at hlen
      | cons b v =>
          have hlen' : u.length = v.length := by simpa using hlen
          have hpoint : ∀ I ∈ calI,
              List.filter (fun x => decide (x ∈ I)) (a :: u) =
              List.filter (fun x => decide (x ∈ I)) (b :: v) :=
            List.map_eq_map_iff.mp hmap
          by_cases hab : a = b
          · subst b
            have hpoint' : ∀ I ∈ calI,
                List.filter (fun x => decide (x ∈ I)) u =
                List.filter (fun x => decide (x ∈ I)) v := by
              intro I hI
              have hIeq := hpoint I hI
              by_cases hm : a ∈ I <;> simp [hm] at hIeq
              · exact hIeq
              · exact hIeq
            have hmap' :
                List.map (fun (I : Finset α) => List.filter (fun x => decide (x ∈ I)) u) calI =
                List.map (fun (I : Finset α) => List.filter (fun x => decide (x ∈ I)) v) calI :=
              List.map_congr_left (fun I hI => hpoint' I hI)
            have huv : u = v := ih v hlen' hmap'
            simp [huv]
          · exfalso
            obtain ⟨I, hI_mem, haI, hbI⟩ := hcov a b hab
            have hIeq := hpoint I hI_mem
            simpa [haI, hbI, hab] using hIeq

/-- If a coloring profile covers all pairs of distinct symbols, the profile output map is injective on words of length n. -/
theorem coloring_channel_output_injective_of_covers_all_pairs {α : Type*} [DecidableEq α]
    (calI : List (Finset α)) (hcov : coloring_covers_all_pairs calI) (n : ℕ) :
    Function.Injective (fun (x : Fin n → α) => coloring_profile_output calI (List.ofFn x)) := by
  intro x y hxy
  have hlist : List.ofFn x = List.ofFn y := by
    apply coloring_channel_output_injective_of_covers_all_pairs_aux calI hcov
    · simp [List.length_ofFn]
    · exact hxy
  exact List.ofFn_injective hlist

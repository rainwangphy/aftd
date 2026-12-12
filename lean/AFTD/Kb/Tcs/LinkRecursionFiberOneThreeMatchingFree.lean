import AFTD.Prelude
import AFTD.Kb.Tcs.IsLeftShifted

/-!
# link_recursion_fiber_one_three_matching_free

Topic: combinatorics   Node: 7d1197dc3837

Provenance: helper lemma. arXiv:2612.17085, The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases r = 4, 5 and 6, Lemma 3.1

Let n and r be natural numbers with 3 * r ≤ n and 1 ≤ r. Let F be an r-uniform left-shifted family of subsets of Fin n containing no three pairwise disjoint members. Let v : Fin n := ⟨n - 1, by omega⟩, and let F1 = (F.filter (fun e => v ∈ e)).image (fun e => e.erase v). Then F1 contains no three pairwise disjoint members (that is, ¬ ∃ a ∈ F1, ∃ b ∈ F1, ∃ c ∈ F1, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c).
-/

/-- The link family at the last vertex of an r-uniform left-shifted family with no 3-matching has no 3-matching when n ≥ 3r. -/
theorem link_recursion_fiber_one_three_matching_free
    (n r : ℕ) (hn : 3 * r ≤ n) (hr : 1 ≤ r)
    (F : Finset (Finset (Fin n)))
    (hF_unif : ∀ e ∈ F, e.card = r)
    (hF_shift : is_left_shifted F)
    (hF_match : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :
    let v : Fin n := ⟨n - 1, by omega⟩
    let F1 := (F.filter (fun e => v ∈ e)).image (fun e => e.erase v)
    ¬ ∃ a ∈ F1, ∃ b ∈ F1, ∃ c ∈ F1, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c := by
  dsimp only
  rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  simp only [Finset.mem_image, Finset.mem_filter] at ha hb hc
  obtain ⟨ea, ⟨heaF, heav⟩, heaeq⟩ := ha
  obtain ⟨eb, ⟨hebF, hebv⟩, hebeq⟩ := hb
  obtain ⟨ec, ⟨hecF, hecv⟩, heceq⟩ := hc
  have hv_a : (⟨n - 1, by omega⟩ : Fin n) ∉ a := by
    rw [← heaeq]; exact Finset.notMem_erase _ _
  have hv_b : (⟨n - 1, by omega⟩ : Fin n) ∉ b := by
    rw [← hebeq]; exact Finset.notMem_erase _ _
  have hv_c : (⟨n - 1, by omega⟩ : Fin n) ∉ c := by
    rw [← heceq]; exact Finset.notMem_erase _ _
  have hcarda : a.card = r - 1 := by
    rw [← heaeq, Finset.card_erase_of_mem heav, hF_unif ea heaF]
  have hcardb : b.card = r - 1 := by
    rw [← hebeq, Finset.card_erase_of_mem hebv, hF_unif eb hebF]
  have hcardc : c.card = r - 1 := by
    rw [← heceq, Finset.card_erase_of_mem hecv, hF_unif ec hecF]
  have hcardT : (a ∪ b ∪ c).card ≤ 3 * (r - 1) := by
    have h1 := Finset.card_union_le (a ∪ b) c
    have h2 := Finset.card_union_le a b
    omega
  have hvT : (⟨n - 1, by omega⟩ : Fin n) ∉ a ∪ b ∪ c := by
    simp [hv_a, hv_b, hv_c]
  have hU : 2 ≤ (Finset.univ \ insert (⟨n - 1, by omega⟩ : Fin n) (a ∪ b ∪ c)).card := by
    have hins : (insert (⟨n - 1, by omega⟩ : Fin n) (a ∪ b ∪ c)).card
        = (a ∪ b ∪ c).card + 1 := Finset.card_insert_of_notMem hvT
    have hc1 : (Finset.univ \ insert (⟨n - 1, by omega⟩ : Fin n) (a ∪ b ∪ c)).card
        = n - ((a ∪ b ∪ c).card + 1) := by
      rw [Finset.card_sdiff]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
      rw [hins]
    omega
  have hU' : 1 < (Finset.univ \ insert (⟨n - 1, by omega⟩ : Fin n) (a ∪ b ∪ c)).card := by
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hU'
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hw
  have hu_ne_v : u ≠ (⟨n - 1, by omega⟩ : Fin n) := by
    intro h; exact hu (h ▸ Finset.mem_insert_self _ _)
  have hw_ne_v : w ≠ (⟨n - 1, by omega⟩ : Fin n) := by
    intro h; exact hw (h ▸ Finset.mem_insert_self _ _)
  have hu_notT : u ∉ a ∪ b ∪ c := fun h => hu (Finset.mem_insert_of_mem h)
  have hw_notT : w ∉ a ∪ b ∪ c := fun h => hw (Finset.mem_insert_of_mem h)
  have hu_a : u ∉ a := fun h => hu_notT (by simp [h])
  have hu_b : u ∉ b := fun h => hu_notT (by simp [h])
  have hu_c : u ∉ c := fun h => hu_notT (by simp [h])
  have hw_a : w ∉ a := fun h => hw_notT (by simp [h])
  have hw_b : w ∉ b := fun h => hw_notT (by simp [h])
  have hw_c : w ∉ c := fun h => hw_notT (by simp [h])
  have huv : u < (⟨n - 1, by omega⟩ : Fin n) := by
    rw [Fin.lt_def]
    show (u : ℕ) < n - 1
    have h1 : (u : ℕ) < n := u.isLt
    have h2 : (u : ℕ) ≠ n - 1 := fun h => hu_ne_v (Fin.eq_of_val_eq h)
    omega
  have hwv : w < (⟨n - 1, by omega⟩ : Fin n) := by
    rw [Fin.lt_def]
    show (w : ℕ) < n - 1
    have h1 : (w : ℕ) < n := w.isLt
    have h2 : (w : ℕ) ≠ n - 1 := fun h => hw_ne_v (Fin.eq_of_val_eq h)
    omega
  have he1F : insert (⟨n - 1, by omega⟩ : Fin n) a ∈ F := by
    rw [← heaeq, Finset.insert_erase heav]
    exact heaF
  have hu_eb : u ∉ eb := by
    rw [← Finset.insert_erase hebv, hebeq]
    simp [hu_ne_v, hu_b]
  have he2F : insert u b ∈ F := by
    have h := hF_shift eb hebF u (⟨n - 1, by omega⟩ : Fin n) hebv hu_eb huv
    simpa [hebeq] using h
  have hw_ec : w ∉ ec := by
    rw [← Finset.insert_erase hecv, heceq]
    simp [hw_ne_v, hw_c]
  have he3F : insert w c ∈ F := by
    have h := hF_shift ec hecF w (⟨n - 1, by omega⟩ : Fin n) hecv hw_ec hwv
    simpa [heceq] using h
  refine hF_match ⟨_, he1F, _, he2F, _, he3F, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, hu_a, hab⟩
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hu_ne_v h'.symm
    · exact hv_b h'
  · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, hw_a, hac⟩
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hw_ne_v h'.symm
    · exact hv_c h'
  · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, hw_b, hbc⟩
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact huw h'
    · exact hu_c h'

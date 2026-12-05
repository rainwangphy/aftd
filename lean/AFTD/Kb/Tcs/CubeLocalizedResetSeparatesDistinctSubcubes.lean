import AFTD.Prelude
import AFTD.Kb.Tcs.CubeLocalizedProjectionHammingNonexpansive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cube_localized_reset_separates_distinct_subcubes

Topic: combinatorics   Node: 6304ef1d068e

Provenance: helper lemma. Off-diagonal detectors for OP-2862, motivated by arXiv:2212.05871 and arXiv:2309.06222; computations 48711 and 48715.

Take two distinct embedded m-dimensional binary subcubes sharing the reserved direction, distinguished either by their coordinate ranges or by a different fixed outside coordinate. Localize to the first by resetting that direction outside it, then apply any map into a set D that changes no other coordinate. If D has more than half the m-cube, the entire image of the other subcube is a proper subset of D.
-/

namespace CubeLocalizedIn1582
noncomputable def embed {m n : ℕ} (e : Fin m ↪ Fin n)
    (base : Fin n → Fin 2) (u : Fin m → Fin 2) : Fin n → Fin 2 := by
  classical
  exact fun j => if h : ∃ i, e i = j then u (Classical.choose h) else base j
end CubeLocalizedIn1582

open Finset in
theorem cube_localized_reset_separates_distinct_subcubes {m n : ℕ}
    (e e' : Fin m ↪ Fin n) (d : Fin m) (base base' : Fin n → Fin 2)
    (hsame : e d = e' d)
    (hdiff : Set.range e ≠ Set.range e' ∨
      (e = e' ∧ ∃ j, j ∉ Set.range e ∧ base j ≠ base' j))
    (D : Finset (Fin m → Fin 2)) (f : (Fin m → Fin 2) → (Fin m → Fin 2))
    (hlarge : 2 ^ (m - 1) < D.card)
    (hrange : ∀ x, f x ∈ D)
    (hfixed : ∀ x i, i ≠ d → f x i = x i) :
    (Finset.univ.image (fun u : Fin m → Fin 2 =>
      f (CubeLocalizedIn1582.proj e d base (CubeLocalizedIn1582.embed e' base' u)))) ⊂ D := by
  classical
  set g := fun u : Fin m → Fin 2 =>
    f (CubeLocalizedIn1582.proj e d base (CubeLocalizedIn1582.embed e' base' u))
  set S := Finset.univ.image g
  have hS_sub_D : S ⊆ D := by
    intro y hy
    simp only [mem_image, mem_univ, true_and, S, g] at hy
    rcases hy with ⟨u, rfl⟩
    exact hrange _
  have hcard_bound (i : Fin m) (c : Fin 2) (A : Finset (Fin m → Fin 2))
      (hA : ∀ x ∈ A, x i = c) : A.card ≤ 2 ^ (m - 1) := by
    have hsub : A ⊆ (univ : Finset (Fin m → Fin 2)).filter (fun x => x i = c) := by
      intro x hx
      simp [hA x hx]
    have hcard := card_le_card hsub
    have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin 2)) i (mem_univ c)
    simp only [Fintype.piFinset_univ, card_univ, Fintype.card_fin] at h
    linarith
  have hS_card : S.card ≤ 2 ^ (m - 1) := by
    rcases hdiff with hrange_ne | ⟨he, j, hj1, hj2⟩
    · -- Case 2: Set.range e ≠ Set.range e'
      have hnot_sub : ¬ Set.range e ⊆ Set.range e' := by
        intro hsub
        have h1 : (Finset.univ.map e : Set (Fin n)) = Set.range e := by ext x; simp
        have h2 : (Finset.univ.map e' : Set (Fin n)) = Set.range e' := by ext x; simp
        have hsub' : (Finset.univ.map e : Set (Fin n)) ⊆ (Finset.univ.map e' : Set (Fin n)) := by
          rw [h1, h2]; exact hsub
        norm_cast at hsub'
        have heq := Finset.eq_of_subset_of_card_le hsub' (by simp)
        have heq' : (Finset.univ.map e : Set (Fin n)) = (Finset.univ.map e' : Set (Fin n)) := by
          exact_mod_cast congrArg ((↑) : Finset (Fin n) → Set (Fin n)) heq
        rw [h1, h2] at heq'
        exact hrange_ne heq'
      obtain ⟨x_elem, ⟨i, rfl⟩, hni⟩ : ∃ y ∈ Set.range e, y ∉ Set.range e' := by
        contrapose! hnot_sub
        exact hnot_sub
      have hid : i ≠ d := by
        intro hid
        apply hni
        rw [hid, hsame]
        exact Set.mem_range_self d
      have h_val : ∀ u, g u i = base' (e i) := by
        intro u
        dsimp [g]
        rw [hfixed _ i hid]
        rw [CubeLocalizedIn1582.proj_off e d base _ i hid]
        dsimp [CubeLocalizedIn1582.embed]
        have hnot : ¬ ∃ j, e' j = e i := by
          rintro ⟨j, hj⟩
          exact hni ⟨j, hj⟩
        rw [dif_neg hnot]
      apply hcard_bound i (base' (e i)) S
      intro y hy
      simp only [mem_image, mem_univ, true_and, S] at hy
      rcases hy with ⟨u, rfl⟩
      exact h_val u
    · -- Case 1: e = e' and ∃ j ∉ range e, base j ≠ base' j
      set h_map := fun u : Fin m → Fin 2 =>
        CubeLocalizedIn1582.proj e d base (CubeLocalizedIn1582.embed e' base' u)
      have h_zero : ∀ u, h_map u d = 0 := by
        intro u
        have hout : CubeLocalizedIn1582.outside e base (CubeLocalizedIn1582.embed e' base' u) := by
          use j
          refine ⟨hj1, ?_⟩
          dsimp [CubeLocalizedIn1582.embed]
          have hnot : ¬ ∃ i, e' i = j := by
            subst he
            rintro ⟨i, hi⟩
            exact hj1 ⟨i, hi⟩
          rw [dif_neg hnot]
          exact hj2.symm
        dsimp [h_map, CubeLocalizedIn1582.proj]
        rw [if_pos ⟨rfl, hout⟩]
      have h_img : S = (univ.image h_map).image f := by
        change univ.image (f ∘ h_map) = _
        rw [image_image]
      rw [h_img]
      apply le_trans card_image_le
      apply hcard_bound d 0 (univ.image h_map)
      intro y hy
      simp only [mem_image, mem_univ, true_and] at hy
      rcases hy with ⟨u, rfl⟩
      exact h_zero u
  rw [ssubset_iff_subset_ne]
  refine ⟨hS_sub_D, ?_⟩
  rintro rfl
  linarith

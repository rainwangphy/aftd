import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pairing_mediocre_rank_bound

Topic: algorithms   Node: f0f9c316676c

Provenance: helper lemma. arXiv:2612.27009 Lemma 5 (Pairing)

Let $2N$ keys be partitioned into $N$ disjoint pairs with injective winner and loser functions such that each loser is strictly smaller than its paired winner under a permutation $\sigma$. If a winner index $m^*$ has at least $j$ winners strictly smaller than it and at least $k$ winners strictly larger than it, then the value of that winner has at least $2j+1$ smaller keys and at least $k$ larger keys among the $2N$ keys, that is, $2j+1 \le \sigma(w(m^*))$ and $\sigma(w(m^*)) + k < 2N$.
-/

/-- A winner exceeding j winners and exceeded by k winners has at least 2j+1 smaller keys and at least k larger keys. -/
theorem pairing_mediocre_rank_bound (N k j : ℕ)
    (winner loser : Fin N → Fin (2 * N))
    (h_inj_w : Function.Injective winner)
    (h_inj_l : Function.Injective loser)
    (h_disj_wl : ∀ m₁ m₂, winner m₁ ≠ loser m₂)
    (σ : Equiv.Perm (Fin (2 * N)))
    (h_win : ∀ m, σ (loser m) < σ (winner m))
    (mstar : Fin N)
    (h_lo : j ≤ Finset.card (Finset.filter (fun m => σ (winner m) < σ (winner mstar)) Finset.univ))
    (h_hi : k ≤ Finset.card (Finset.filter (fun m => σ (winner mstar) < σ (winner m)) Finset.univ)) :
    2 * j + 1 ≤ (σ (winner mstar)).val ∧ (σ (winner mstar)).val + k < 2 * N := by
  let r : Fin (2 * N) := σ (winner mstar)
  let A : Finset (Fin N) := Finset.univ.filter (fun m => σ (winner m) < r)
  let B : Finset (Fin N) := Finset.univ.filter (fun m => r < σ (winner m))
  have hAcard : j ≤ A.card := by simpa [A, r] using h_lo
  have hBcard : k ≤ B.card := by simpa [B, r] using h_hi
  have hlo : 2 * j + 1 ≤ r.val := by
    let WA : Finset (Fin (2 * N)) := A.image (fun m => σ (winner m))
    let LA : Finset (Fin (2 * N)) := A.image (fun m => σ (loser m))
    have hWA_sub : WA ⊆ Finset.Iio r := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Iio]
      exact (Finset.mem_filter.mp hm).2
    have hLA_sub : LA ⊆ Finset.Iio r := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Iio]
      exact lt_trans (h_win m) (Finset.mem_filter.mp hm).2
    have hLstar_sub : σ (loser mstar) ∈ Finset.Iio r := by
      rw [Finset.mem_Iio]
      exact h_win mstar
    have hWA_LA : Disjoint WA LA := by
      rw [Finset.disjoint_left]
      intro x hxW hxL
      obtain ⟨m1, _, h1⟩ := Finset.mem_image.mp hxW
      obtain ⟨m2, _, h2⟩ := Finset.mem_image.mp hxL
      have hsig : σ (winner m1) = σ (loser m2) := h1.trans h2.symm
      have hwle : winner m1 = loser m2 := σ.injective hsig
      exact h_disj_wl m1 m2 hwle
    have hstar_notWA : σ (loser mstar) ∉ WA := by
      intro hmem
      obtain ⟨m, _, hEq⟩ := Finset.mem_image.mp hmem
      have hwle : winner m = loser mstar := σ.injective hEq
      exact h_disj_wl m mstar hwle
    have hstar_notLA : σ (loser mstar) ∉ LA := by
      intro hmem
      obtain ⟨m, hmA, hEq⟩ := Finset.mem_image.mp hmem
      have hll : loser m = loser mstar := σ.injective hEq
      have hmm : m = mstar := h_inj_l hll
      subst m
      have hrlt : σ (winner mstar) < r := (Finset.mem_filter.mp hmA).2
      rw [show r = σ (winner mstar) from rfl] at hrlt
      exact (lt_irrefl (σ (winner mstar))) hrlt
    have hdisjU : Disjoint (WA ∪ LA) {σ (loser mstar)} := by
      rw [Finset.disjoint_left]
      intro x hxU hxS
      rw [Finset.mem_singleton] at hxS
      subst x
      rcases Finset.mem_union.mp hxU with hW | hL
      · exact hstar_notWA hW
      · exact hstar_notLA hL
    let U : Finset (Fin (2 * N)) := (WA ∪ LA) ∪ {σ (loser mstar)}
    have hU_sub : U ⊆ Finset.Iio r := by
      intro x hx
      rcases Finset.mem_union.mp hx with hWL | hS
      · rcases Finset.mem_union.mp hWL with hW | hL
        · exact hWA_sub hW
        · exact hLA_sub hL
      · rw [Finset.mem_singleton] at hS
        subst x
        exact hLstar_sub
    have hfunW : Function.Injective (fun m : Fin N => σ (winner m)) := by
      intro m1 m2 h
      exact h_inj_w (σ.injective h)
    have hfunL : Function.Injective (fun m : Fin N => σ (loser m)) := by
      intro m1 m2 h
      exact h_inj_l (σ.injective h)
    have hUcard : U.card = 2 * A.card + 1 := by
      dsimp [U]
      rw [Finset.card_union_of_disjoint hdisjU]
      rw [Finset.card_union_of_disjoint hWA_LA]
      rw [Finset.card_image_of_injective A hfunW,
          Finset.card_image_of_injective A hfunL]
      simp
      omega
    have hle_card : U.card ≤ (Finset.Iio r).card := Finset.card_le_card hU_sub
    rw [hUcard, Fin.card_Iio] at hle_card
    omega
  have hhi : r.val + k < 2 * N := by
    let WB : Finset (Fin (2 * N)) := B.image (fun m => σ (winner m))
    have hWB_sub : WB ⊆ Finset.Ioi r := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Ioi]
      exact (Finset.mem_filter.mp hm).2
    have hfunW : Function.Injective (fun m : Fin N => σ (winner m)) := by
      intro m1 m2 h
      exact h_inj_w (σ.injective h)
    have hWBcard : WB.card = B.card := Finset.card_image_of_injective B hfunW
    have hle_card : WB.card ≤ (Finset.Ioi r).card := Finset.card_le_card hWB_sub
    rw [hWBcard, Fin.card_Ioi] at hle_card
    have hr_lt : r.val < 2 * N := r.isLt
    have hk_le : k ≤ 2 * N - 1 - r.val := le_trans hBcard hle_card
    omega
  exact ⟨by simpa [r] using hlo, by simpa [r] using hhi⟩

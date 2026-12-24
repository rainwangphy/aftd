import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReservePrice
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite

/-!
# epmms_sorted_four_largest

Topic: fair_division   Node: 131dfa842320

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

For any four distinct voter indices a,b,c,i, nonnegative additive valuations, sorted X,Y and complement, traps of a and b, reciprocal prices, and insistence by b against a outside X, let δ be positive and bound the value to a of each good in Y. Then total value to a less four copies of the value of X is strictly less than 30 times δ.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins E3130.Fill

theorem epmms_sorted_four_largest {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (δ : ℝ) (pos : 0 < δ) (small : ∀ j ∈ Y, u a j ≤ δ) :
    excess (u a) X < 30 * δ := by
  have hYnon : Y.Nonempty := by
    rcases together hu e o ta tb ab with
      ⟨D, E, F, _hfour, hDa, _hDb, _hdisj, _hya, _hyb, _hnt⟩
    have hDlt : worth (u a) D < worth (u a) Y := hDa.1
    by_contra hnot
    have hYempty : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hDnonneg : 0 ≤ worth (u a) D := by
      unfold worth additive_valuation
      exact Finset.sum_nonneg (fun j _ => hu a j)
    have hYzero : worth (u a) Y = 0 := by
      simp [worth, additive_valuation, hYempty]
    linarith
  have hTop_exists : ∃ (T : Goods m) (g : Fin m), Top (u b) Y T g ∧ T.card ≤ 4 := by
    by_cases hY4 : Y.card ≤ 4
    · obtain ⟨g, hgY, hgmax⟩ := Finset.exists_max_image Y (u b) hYnon
      refine ⟨Y, g, ?_, hY4⟩
      refine ⟨?_, hgY, hgmax, ?_⟩
      · intro j hj
        exact hj
      · intro j hj
        rcases Finset.mem_sdiff.mp hj with ⟨hjY, hjNY⟩
        exact absurd hjY hjNY
    · have hYge : 5 ≤ Y.card := by omega
      obtain ⟨g, hgY, hgmax⟩ := Finset.exists_max_image Y (u b) hYnon
      have hS1cardEq : (Y.erase g).card = Y.card - 1 :=
        Finset.card_erase_of_mem hgY
      have hS1non : (Y.erase g).Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨h2, hh2S1, hh2max⟩ :=
        Finset.exists_max_image (Y.erase g) (u b) hS1non
      have hS2cardEq : ((Y.erase g).erase h2).card = (Y.erase g).card - 1 :=
        Finset.card_erase_of_mem hh2S1
      have hS2non : ((Y.erase g).erase h2).Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨h3, hh3S2, hh3max⟩ :=
        Finset.exists_max_image ((Y.erase g).erase h2) (u b) hS2non
      have hS3cardEq : (((Y.erase g).erase h2).erase h3).card =
          ((Y.erase g).erase h2).card - 1 :=
        Finset.card_erase_of_mem hh3S2
      have hS3non : (((Y.erase g).erase h2).erase h3).Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨h4, hh4S3, hh4max⟩ :=
        Finset.exists_max_image (((Y.erase g).erase h2).erase h3) (u b) hS3non
      have h2Y : h2 ∈ Y := Finset.mem_of_mem_erase hh2S1
      have h2g : h2 ≠ g := Finset.ne_of_mem_erase hh2S1
      have h3S1 : h3 ∈ Y.erase g := Finset.mem_of_mem_erase hh3S2
      have h3Y : h3 ∈ Y := Finset.mem_of_mem_erase h3S1
      have h3h2 : h3 ≠ h2 := Finset.ne_of_mem_erase hh3S2
      have h3g : h3 ≠ g := Finset.ne_of_mem_erase h3S1
      have h4S2 : h4 ∈ (Y.erase g).erase h2 := Finset.mem_of_mem_erase hh4S3
      have h4S1 : h4 ∈ Y.erase g := Finset.mem_of_mem_erase h4S2
      have h4Y : h4 ∈ Y := Finset.mem_of_mem_erase h4S1
      have h4h3 : h4 ≠ h3 := Finset.ne_of_mem_erase hh4S3
      have h4h2 : h4 ≠ h2 := Finset.ne_of_mem_erase h4S2
      have h4g : h4 ≠ g := Finset.ne_of_mem_erase h4S1
      have h2h3 : h2 ≠ h3 := Ne.symm h3h2
      have h2h4 : h2 ≠ h4 := Ne.symm h4h2
      have h3h4 : h3 ≠ h4 := Ne.symm h4h3
      let R : Goods m := {h2, h3, h4}
      let T : Goods m := insert g R
      have hgR : g ∉ R := by
        simp [R, Ne.symm h2g, Ne.symm h3g, Ne.symm h4g]
      have hTsub : T ⊆ Y := by
        intro j hj
        simp only [T, R, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        exacts [hgY, h2Y, h3Y, h4Y]
      have hTdiff : T \ {g} = R := by
        rw [Finset.sdiff_singleton_eq_erase]
        dsimp [T]
        exact Finset.erase_insert hgR
      have hRsum : worth (u b) R = u b h2 + u b h3 + u b h4 := by
        simp [R, worth, additive_valuation, h2h3, h2h4, h3h4]
        ring
      have hTcard : T.card ≤ 4 := by
        have hRcard : R.card ≤ 3 := by
          dsimp [R]
          have ha : ({h2, h3, h4} : Goods m).card ≤ ({h3, h4} : Goods m).card + 1 :=
            Finset.card_insert_le h2 ({h3, h4} : Goods m)
          have hb : ({h3, h4} : Goods m).card ≤ ({h4} : Goods m).card + 1 :=
            Finset.card_insert_le h3 ({h4} : Goods m)
          have hc : ({h4} : Goods m).card = 1 := by simp
          omega
        dsimp [T]
        have := Finset.card_insert_le g R
        omega
      refine ⟨T, g, ?_, hTcard⟩
      refine ⟨hTsub, ?_, ?_, ?_⟩
      · simp [T]
      · intro j hj
        exact hgmax j (hTsub hj)
      · intro j hj
        rcases Finset.mem_sdiff.mp hj with ⟨hjY, hjTnot⟩
        have hjg : j ≠ g := by
          intro hjeq
          exact hjTnot (by simp [T, hjeq])
        have hjh2 : j ≠ h2 := by
          intro hjeq
          exact hjTnot (by simp [T, R, hjeq])
        have hjh3 : j ≠ h3 := by
          intro hjeq
          exact hjTnot (by simp [T, R, hjeq])
        have hjh4 : j ≠ h4 := by
          intro hjeq
          exact hjTnot (by simp [T, R, hjeq])
        have hjS1 : j ∈ Y.erase g := Finset.mem_erase.mpr ⟨hjg, hjY⟩
        have hjS2 : j ∈ (Y.erase g).erase h2 := Finset.mem_erase.mpr ⟨hjh2, hjS1⟩
        have hjS3 : j ∈ ((Y.erase g).erase h2).erase h3 :=
          Finset.mem_erase.mpr ⟨hjh3, hjS2⟩
        have hj2 : u b j ≤ u b h2 := hh2max j hjS1
        have hj3 : u b j ≤ u b h3 := hh3max j hjS2
        have hj4 : u b j ≤ u b h4 := hh4max j hjS3
        rw [hTdiff, hRsum]
        linarith
  rcases hTop_exists with ⟨T, g, hTop, hTcard⟩
  have hTbound : worth (u a) T ≤ 4 * δ := by
    have hsum : worth (u a) T ≤ T.card * δ := by
      unfold worth additive_valuation
      calc
        ∑ j ∈ T, u a j ≤ ∑ j ∈ T, δ := by
          exact Finset.sum_le_sum (fun j hj => small j (hTop.sub hj))
        _ = T.card * δ := by simp
    calc
      worth (u a) T ≤ T.card * δ := hsum
      _ ≤ 4 * δ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (le_of_lt pos)
  have hres :=
    epmms_sorted_reserve_price u hu a b c i e X Y o ta tb ab ba h T g hTop δ pos small
  calc
    excess (u a) X < 4 * worth (u a) T + 14 * δ := hres
    _ ≤ 4 * (4 * δ) + 14 * δ := by linarith
    _ = 30 * δ := by ring

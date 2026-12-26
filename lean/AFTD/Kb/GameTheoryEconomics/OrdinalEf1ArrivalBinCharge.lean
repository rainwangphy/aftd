import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ArrivalQuietBin

/-!
# ordinal_ef1_arrival_bin_charge

Topic: fair_division   Node: 3f707dadfc65

Provenance: helper lemma. Step towards ordinal_ef1_adversary_lower for OP-4470. Adapted from the disjoint comparison method and arrival construction in the OP-4259 technique note.

Start with a bin of 2nr+k goods. Shift the bin by one rank nr times, insert one good at local rank nr during the next r steps, then shift it by one nr more times. The origin may vary freely during the middle phase. Every allocation injective within aligned rounds at every view pays at least r owner changes within the evolving bin.
-/

open Finset

set_option maxHeartbeats 900000 in

theorem ordinal_ef1_arrival_bin_charge (n r k p : ℕ) (hn : 2 ≤ n) (_hr : 1 ≤ r)
    (O : ℕ → ℕ) (x : ℕ → ℕ → Fin n) :
    let a := n*r
    let D := a+r+a
    let w := fun s => 2*a+k+(if p < s then 1 else 0)
    a ≤ p → p < a+r →
    (∀ s ≤ D, ∀ i < w s, ∀ j < w s,
      (O s+i) / n = (O s+j) / n → x s i = x s j → i = j) →
    (∀ s, s < a ∨ a+r ≤ s ∧ s < D → O (s+1) = O s + 1) →
    r ≤ ∑ s ∈ Finset.range D, ((Finset.range (w s)).filter (fun i =>
      x (s+1) (i + if s = p ∧ a ≤ i then 1 else 0) ≠ x s i)).card := by
  intro a D w hp hpa hfair hfront
  let step (s i : ℕ) := i + if s = p ∧ a ≤ i then 1 else 0
  let bad (s : ℕ) := (range (w s)).filter (fun i => x (s+1) (step s i) ≠ x s i)
  let c (s : ℕ) := (bad s).card
  by_contra! small
  change ∑ s ∈ range D, c s < r at small
  have hn' : 0 < n := by omega
  have ha : r ≤ a := Nat.le_mul_of_pos_left _ hn'
  have phase (b : ℕ) (hb : b = 0 ∨ b = a+r) :
      ∃ t, b ≤ t ∧ t < b+a ∧
        (∀ i j, i < j → j < w b → j < i+n → x t i ≠ x t j) ∧
        (∀ i, i+a < w b → x t i = x t (i+a)) := by
    have hend : b+a ≤ D := by unfold D; omega
    have hc : ∑ j ∈ range a, c (b+j) < r := by
      have h := (sum_le_sum_of_subset (f := c) (range_mono hend)).trans_lt small
      rw [sum_range_add] at h
      omega
    have width (s : ℕ) (l : b ≤ s) (u : s < b+a) : w b = w s := by
      dsimp only [w]
      split_ifs <;> omega
    refine ordinal_ef1_arrival_quiet_bin hn' O c x hc ?_ ?_ ?_
    · intro s l u
      rw [width s l u]
      exact hfair s (by omega)
    · intro s l u
      exact hfront s (by omega)
    · intro s l u hz i hi
      have he : bad s = ∅ := card_eq_zero.mp hz
      have hi' : i < w s := (width s l u) ▸ hi
      have hstep : step s i = i := by
        dsimp only [step]
        rw [if_neg (by omega), Nat.add_zero]
      by_contra hne
      have hmem : i ∈ bad s := mem_filter.mpr ⟨mem_range.mpr hi', by rw [hstep]; exact hne⟩
      simp [he] at hmem
  obtain ⟨u, _, hu, _, hper⟩ := phase 0 (.inl rfl)
  obtain ⟨v, hv, hv', hnear, hper'⟩ := phase (a+r) (.inr rfl)
  -- Project a change on either flank to the comparison it can spoil.
  let R (s i : ℕ) := i+a+(if p < s then 1 else 0)
  let tag (s j : ℕ) := if j < a then j else j-(a+(if p < s then 1 else 0))
  have few : ((range D).biUnion fun s => (bad s).image (tag s)).card < (range r).card := by
    rw [card_range]
    exact card_biUnion_le.trans_lt ((sum_le_sum (fun _ _ => card_image_le)).trans_lt small)
  obtain ⟨i, hi, good⟩ := exists_mem_notMem_of_card_lt_card few
  have hir := mem_range.mp hi
  have stay (s : ℕ) (hs : s < D) (j : ℕ) (hj : j < w s) (ht : tag s j = i) :
      x (s+1) (step s j) = x s j := by
    by_contra hne
    exact good (mem_biUnion.mpr ⟨s, mem_range.mpr hs,
      mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hne⟩, ht⟩⟩)
  have track (s : ℕ) (hs : s ≤ D) :
      x s i = x 0 i ∧ x s (R s i) = x 0 (R 0 i) := by
    induction s with
    | zero => exact ⟨rfl,rfl⟩
    | succ s ih =>
      obtain ⟨l,m⟩ := ih (by omega)
      have l' := stay s hs i (by dsimp only [w]; omega)
        (by dsimp only [tag]; rw [if_pos (by omega)])
      have m' := stay s hs (R s i) (by dsimp only [w, R]; omega)
        (by dsimp only [tag, R]; rw [if_neg (by omega)]; omega)
      rw [show step s i = i by dsimp only [step]; rw [if_neg (by omega), Nat.add_zero]] at l'
      rw [show step s (R s i) = R (s+1) i by dsimp only [R, step]; split_ifs <;> omega] at m'
      exact ⟨l'.trans l, m'.trans m⟩
  obtain ⟨ul,ur⟩ := track u (by unfold D; omega)
  obtain ⟨vl,vr⟩ := track v hv'.le
  rw [show R u i = i+a by dsimp only [R]; rw [if_neg (by omega), Nat.add_zero]] at ur
  rw [show R v i = i+a+1 by dsimp only [R]; rw [if_pos (by omega)]] at vr
  have e := hper i (by dsimp only [w]; omega)
  have bound : i+a+1 < w (a+r) := by dsimp only [w]; rw [if_pos hpa]; omega
  have e' := hper' i (by omega)
  apply hnear (i+a) (i+a+1) (by omega) bound (by omega)
  exact e'.symm.trans (vl.trans (ul.symm.trans (e.trans (ur.trans vr.symm))))

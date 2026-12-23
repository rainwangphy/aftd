import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_four_initial_stock_pair

Topic: fair_division   Node: ef773e301bcf

Provenance: original. Related work: OP-4191, IN-2644. The three rows describe the noncutters after a four-way equal cut by an agent with the earliest first-quarter mark. The average-only shortcut fails in 76014. Experiments 76037, 76040 and 76042 suggested the following replacement.

Let K be a linearly ordered field and w be three rows of four elements of K indexed from 0. Suppose in each row the entry in column 0 is at most the mean of the four entries. There exist distinct rows b,c and distinct columns h,s other than 0 with w(b,s) ≤ w(b,h) and w(b,h)+w(b,s) ≥ 2w(b,r) for each remaining column r, such that either w(c,h)+w(c,s) ≥ 2w(c,r) for every remaining r, or w(c,s) ≥ w(c,r) for every remaining r.
-/

def cake_four_initial_stock_pair_c1 : Fin 4 := 1
def cake_four_initial_stock_pair_c2 : Fin 4 := 2
def cake_four_initial_stock_pair_c3 : Fin 4 := 3

def cake_four_initial_stock_pair_pair : Fin 6 → Fin 4 × Fin 4
  | 0 => (cake_four_initial_stock_pair_c1, cake_four_initial_stock_pair_c2)
  | 1 => (cake_four_initial_stock_pair_c1, cake_four_initial_stock_pair_c3)
  | 2 => (cake_four_initial_stock_pair_c2, cake_four_initial_stock_pair_c1)
  | 3 => (cake_four_initial_stock_pair_c2, cake_four_initial_stock_pair_c3)
  | 4 => (cake_four_initial_stock_pair_c3, cake_four_initial_stock_pair_c1)
  | 5 => (cake_four_initial_stock_pair_c3, cake_four_initial_stock_pair_c2)

def cake_four_initial_stock_pair_third : Fin 6 → Fin 4
  | 0 => cake_four_initial_stock_pair_c3
  | 1 => cake_four_initial_stock_pair_c2
  | 2 => cake_four_initial_stock_pair_c3
  | 3 => cake_four_initial_stock_pair_c1
  | 4 => cake_four_initial_stock_pair_c2
  | 5 => cake_four_initial_stock_pair_c1

lemma cake_four_initial_stock_pair_comb : ∀ (f : Fin 3 → Fin 6),
    ∃ (b c : Fin 3), b ≠ c ∧
      (((cake_four_initial_stock_pair_pair (f b)).1 = (cake_four_initial_stock_pair_pair (f c)).1 ∧
        (cake_four_initial_stock_pair_pair (f b)).2 = (cake_four_initial_stock_pair_pair (f c)).2) ∨
       ((cake_four_initial_stock_pair_pair (f b)).1 = (cake_four_initial_stock_pair_pair (f c)).2 ∧
        (cake_four_initial_stock_pair_pair (f b)).2 = (cake_four_initial_stock_pair_pair (f c)).1) ∨
       ((cake_four_initial_stock_pair_pair (f b)).2 = (cake_four_initial_stock_pair_pair (f c)).1)) := by
  decide

lemma cake_four_initial_stock_pair_fst_ne_zero (k : Fin 6) : (cake_four_initial_stock_pair_pair k).1 ≠ 0 := by
  revert k; decide

lemma cake_four_initial_stock_pair_snd_ne_zero (k : Fin 6) : (cake_four_initial_stock_pair_pair k).2 ≠ 0 := by
  revert k; decide

lemma cake_four_initial_stock_pair_fst_ne_snd (k : Fin 6) :
    (cake_four_initial_stock_pair_pair k).1 ≠ (cake_four_initial_stock_pair_pair k).2 := by
  revert k; decide

lemma cake_four_initial_stock_pair_remaining (k : Fin 6) (r : Fin 4)
    (h1 : r ≠ (cake_four_initial_stock_pair_pair k).1)
    (h2 : r ≠ (cake_four_initial_stock_pair_pair k).2) :
    r = 0 ∨ r = cake_four_initial_stock_pair_third k := by
  revert k r h1 h2; decide

lemma cake_four_initial_stock_pair_all_cases (k : Fin 6) (r : Fin 4) :
    r = 0 ∨ r = (cake_four_initial_stock_pair_pair k).1 ∨
    r = (cake_four_initial_stock_pair_pair k).2 ∨
    r = cake_four_initial_stock_pair_third k := by
  revert k r; decide

lemma cake_four_initial_stock_pair_sum {K : Type} [AddCommMonoid K] (v : Fin 4 → K) (k : Fin 6) :
    v 0 + v 1 + v 2 + v 3 =
      v 0 + v (cake_four_initial_stock_pair_pair k).1 +
        v (cake_four_initial_stock_pair_pair k).2 +
        v (cake_four_initial_stock_pair_third k) := by
  fin_cases k <;> simp [cake_four_initial_stock_pair_pair, cake_four_initial_stock_pair_third,
    cake_four_initial_stock_pair_c1, cake_four_initial_stock_pair_c2, cake_four_initial_stock_pair_c3] <;> abel

lemma cake_four_initial_stock_pair_sort {K : Type} [LinearOrder K] (v : Fin 4 → K) :
    ∃ k : Fin 6, v (cake_four_initial_stock_pair_third k) ≤ v (cake_four_initial_stock_pair_pair k).2 ∧
      v (cake_four_initial_stock_pair_pair k).2 ≤ v (cake_four_initial_stock_pair_pair k).1 := by
  rcases le_total (v 1) (v 2) with h12 | h21
  · rcases le_total (v 2) (v 3) with h23 | h32
    · use 5; exact ⟨h12, h23⟩
    · rcases le_total (v 1) (v 3) with h13 | h31
      · use 3; exact ⟨h13, h32⟩
      · use 2; exact ⟨h31, h12⟩
  · rcases le_total (v 1) (v 3) with h13 | h31
    · use 4; exact ⟨h21, h13⟩
    · rcases le_total (v 2) (v 3) with h23 | h32
      · use 1; exact ⟨h23, h31⟩
      · use 0; exact ⟨h32, h21⟩

lemma cake_four_initial_stock_pair_avg_dom {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 4 → K) (k : Fin 6)
    (hsmall : 4 * v 0 ≤ v 0 + v 1 + v 2 + v 3)
    (ht_s : v (cake_four_initial_stock_pair_third k) ≤ v (cake_four_initial_stock_pair_pair k).2)
    (hs_h : v (cake_four_initial_stock_pair_pair k).2 ≤ v (cake_four_initial_stock_pair_pair k).1)
    (r : Fin 4)
    (hr1 : r ≠ (cake_four_initial_stock_pair_pair k).1)
    (hr2 : r ≠ (cake_four_initial_stock_pair_pair k).2) :
    2 * v r ≤ v (cake_four_initial_stock_pair_pair k).1 + v (cake_four_initial_stock_pair_pair k).2 := by
  rcases cake_four_initial_stock_pair_remaining k r hr1 hr2 with rfl | rfl
  · have hsum := cake_four_initial_stock_pair_sum v k
    linarith
  · linarith

lemma cake_four_initial_stock_pair_max_dom {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 4 → K) (k : Fin 6)
    (hsmall : 4 * v 0 ≤ v 0 + v 1 + v 2 + v 3)
    (ht_s : v (cake_four_initial_stock_pair_third k) ≤ v (cake_four_initial_stock_pair_pair k).2)
    (hs_h : v (cake_four_initial_stock_pair_pair k).2 ≤ v (cake_four_initial_stock_pair_pair k).1)
    (r : Fin 4) :
    v r ≤ v (cake_four_initial_stock_pair_pair k).1 := by
  rcases cake_four_initial_stock_pair_all_cases k r with rfl | rfl | rfl | rfl
  · have hsum := cake_four_initial_stock_pair_sum v k
    linarith
  · rfl
  · linarith
  · linarith

theorem cake_four_initial_stock_pair {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Fin 3 → Fin 4 → K)
    (small : ∀ i, 4*w i 0 ≤ w i 0 + w i 1 + w i 2 + w i 3) :
    ∃ (b c : Fin 3) (h s : Fin 4), b ≠ c ∧ h ≠ 0 ∧ s ≠ 0 ∧ h ≠ s ∧
      w b s ≤ w b h ∧ (∀ r, r ≠ h → r ≠ s → 2*w b r ≤ w b h + w b s) ∧
      ((∀ r, r ≠ h → r ≠ s → 2*w c r ≤ w c h + w c s) ∨
       (∀ r, r ≠ h → r ≠ s → w c r ≤ w c s)) := by
  choose f hf using fun i => cake_four_initial_stock_pair_sort (w i)
  obtain ⟨b, c, hbc, hcases⟩ := cake_four_initial_stock_pair_comb f
  let h := (cake_four_initial_stock_pair_pair (f b)).1
  let s := (cake_four_initial_stock_pair_pair (f b)).2
  refine ⟨b, c, h, s, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cake_four_initial_stock_pair_fst_ne_zero (f b)
  · exact cake_four_initial_stock_pair_snd_ne_zero (f b)
  · exact cake_four_initial_stock_pair_fst_ne_snd (f b)
  · exact (hf b).2
  · intro r hr_h hr_s
    exact cake_four_initial_stock_pair_avg_dom (w b) (f b) (small b) (hf b).1 (hf b).2 r hr_h hr_s
  · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · left
      intro r hr_h hr_s
      have hr1 : r ≠ (cake_four_initial_stock_pair_pair (f c)).1 := by rw [← h1]; exact hr_h
      have hr2 : r ≠ (cake_four_initial_stock_pair_pair (f c)).2 := by rw [← h2]; exact hr_s
      have hd := cake_four_initial_stock_pair_avg_dom (w c) (f c) (small c) (hf c).1 (hf c).2 r hr1 hr2
      dsimp only [h, s]
      rw [h1, h2]
      exact hd
    · left
      intro r hr_h hr_s
      have hr2 : r ≠ (cake_four_initial_stock_pair_pair (f c)).2 := by rw [← h1]; exact hr_h
      have hr1 : r ≠ (cake_four_initial_stock_pair_pair (f c)).1 := by rw [← h2]; exact hr_s
      have hd := cake_four_initial_stock_pair_avg_dom (w c) (f c) (small c) (hf c).1 (hf c).2 r hr1 hr2
      dsimp only [h, s]
      rw [h1, h2, add_comm]
      exact hd
    · right
      intro r hr_h hr_s
      dsimp only [s]
      rw [h1]
      exact cake_four_initial_stock_pair_max_dom (w c) (f c) (small c) (hf c).1 (hf c).2 r

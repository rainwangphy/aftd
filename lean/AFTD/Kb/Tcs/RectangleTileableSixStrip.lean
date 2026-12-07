import AFTD.Prelude
import AFTD.Kb.Tcs.RectangleTileable

/-!
# rectangle_tileable_six_strip

Topic: combinatorics   Node: f95a0edb9d13

Provenance: formalization of a published result. Source: arXiv:2612.02855 Section 2.3

For every natural number k ≥ 2, a 6 by k rectangle can be tiled by squares of side lengths belonging to {2, 3}.
-/

open Finset

def rectangle_tileable_six_strip_tile (m n r c s : ℕ) : Finset (Fin m × Fin n) :=
  Finset.filter (fun p => r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s) Finset.univ

theorem rectangle_tileable_six_strip_two : rectangle_tileable {2, 3} 6 2 := by
  unfold rectangle_tileable
  let P : Finset (Finset (Fin 6 × Fin 2)) :=
    {rectangle_tileable_six_strip_tile 6 2 0 0 2,
     rectangle_tileable_six_strip_tile 6 2 2 0 2,
     rectangle_tileable_six_strip_tile 6 2 4 0 2}
  refine ⟨P, ?_, ?_⟩
  · intro sq hsq
    simp only [P, mem_insert, mem_singleton] at hsq
    rcases hsq with rfl | rfl | rfl
    · exact ⟨2, Or.inl rfl, by decide, 0, 0, by decide, by decide, rfl⟩
    · exact ⟨2, Or.inl rfl, by decide, 2, 0, by decide, by decide, rfl⟩
    · exact ⟨2, Or.inl rfl, by decide, 4, 0, by decide, by decide, rfl⟩
  · intro p
    fin_cases p
    all_goals
      first
      | refine ⟨rectangle_tileable_six_strip_tile 6 2 0 0 2, ⟨by decide, by decide⟩, ?_⟩
      | refine ⟨rectangle_tileable_six_strip_tile 6 2 2 0 2, ⟨by decide, by decide⟩, ?_⟩
      | refine ⟨rectangle_tileable_six_strip_tile 6 2 4 0 2, ⟨by decide, by decide⟩, ?_⟩
    all_goals
      intro y ⟨hy1, hy2⟩
      simp only [P, mem_insert, mem_singleton] at hy1
      rcases hy1 with rfl | rfl | rfl <;> revert hy2 <;> decide

theorem rectangle_tileable_six_strip_three : rectangle_tileable {2, 3} 6 3 := by
  unfold rectangle_tileable
  let P : Finset (Finset (Fin 6 × Fin 3)) :=
    {rectangle_tileable_six_strip_tile 6 3 0 0 3,
     rectangle_tileable_six_strip_tile 6 3 3 0 3}
  refine ⟨P, ?_, ?_⟩
  · intro sq hsq
    simp only [P, mem_insert, mem_singleton] at hsq
    rcases hsq with rfl | rfl
    · exact ⟨3, Or.inr rfl, by decide, 0, 0, by decide, by decide, rfl⟩
    · exact ⟨3, Or.inr rfl, by decide, 3, 0, by decide, by decide, rfl⟩
  · intro p
    fin_cases p
    all_goals
      first
      | refine ⟨rectangle_tileable_six_strip_tile 6 3 0 0 3, ⟨by decide, by decide⟩, ?_⟩
      | refine ⟨rectangle_tileable_six_strip_tile 6 3 3 0 3, ⟨by decide, by decide⟩, ?_⟩
    all_goals
      intro y ⟨hy1, hy2⟩
      simp only [P, mem_insert, mem_singleton] at hy1
      rcases hy1 with rfl | rfl <;> revert hy2 <;> decide

def rectangle_tileable_six_strip_shift_left {m k1 : ℕ} (k2 : ℕ) (sq : Finset (Fin m × Fin k1)) :
    Finset (Fin m × Fin (k1 + k2)) :=
  sq.image (fun p => (p.1, Fin.castAdd k2 p.2))

def rectangle_tileable_six_strip_shift_right {m k2 : ℕ} (k1 : ℕ) (sq : Finset (Fin m × Fin k2)) :
    Finset (Fin m × Fin (k1 + k2)) :=
  sq.image (fun p => (p.1, Fin.natAdd k1 p.2))

lemma rectangle_tileable_six_strip_shift_left_eq {m k1 k2 r c s : ℕ} (_hc : c + s ≤ k1)
    (sq : Finset (Fin m × Fin k1))
    (hsq : sq = ({p | r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s} : Finset (Fin m × Fin k1))) :
    rectangle_tileable_six_strip_shift_left k2 sq =
      ({p | r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s} : Finset (Fin m × Fin (k1 + k2))) := by
  ext ⟨pr, pc⟩
  simp only [rectangle_tileable_six_strip_shift_left, mem_image, hsq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨qr, qc⟩, ⟨hr1, hr2, hc1, hc2⟩, heq⟩
    injection heq with heq1 heq2
    subst heq1 heq2
    simp only [Fin.val_castAdd]
    exact ⟨hr1, hr2, hc1, hc2⟩
  · rintro ⟨hr1, hr2, hc1, hc2⟩
    have hpc : pc.val < k1 := by omega
    refine ⟨(pr, ⟨pc.val, hpc⟩), ⟨hr1, hr2, hc1, hc2⟩, ?_⟩
    ext <;> simp

lemma rectangle_tileable_six_strip_shift_right_eq {m k1 k2 r c s : ℕ} (_hc : c + s ≤ k2)
    (sq : Finset (Fin m × Fin k2))
    (hsq : sq = ({p | r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s} : Finset (Fin m × Fin k2))) :
    rectangle_tileable_six_strip_shift_right k1 sq =
      ({p | r ≤ p.1.val ∧ p.1.val < r + s ∧ (k1 + c) ≤ p.2.val ∧ p.2.val < (k1 + c) + s} : Finset (Fin m × Fin (k1 + k2))) := by
  ext ⟨pr, pc⟩
  simp only [rectangle_tileable_six_strip_shift_right, mem_image, hsq, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨qr, qc⟩, ⟨hr1, hr2, hc1, hc2⟩, heq⟩
    dsimp at hr1 hr2 hc1 hc2
    injection heq with heq1 heq2
    subst heq1 heq2
    simp only [Fin.val_natAdd]
    refine ⟨hr1, hr2, by omega, by omega⟩
  · rintro ⟨hr1, hr2, hc1, hc2⟩
    have hpc1 : k1 ≤ pc.val := by omega
    have hpc2 : pc.val - k1 < k2 := by omega
    refine ⟨(pr, ⟨pc.val - k1, hpc2⟩), ⟨hr1, hr2, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    ext
    · rfl
    · simp only [Fin.val_natAdd]
      omega

lemma rectangle_tileable_six_strip_lt_of_mem_shift_left {m k1 k2 : ℕ} {sq : Finset (Fin m × Fin k1)}
    {p : Fin m × Fin (k1 + k2)} (hp : p ∈ rectangle_tileable_six_strip_shift_left k2 sq) : p.2.val < k1 := by
  simp only [rectangle_tileable_six_strip_shift_left, mem_image] at hp
  rcases hp with ⟨q, _, rfl⟩
  simp only [Fin.val_castAdd, Fin.isLt]

lemma rectangle_tileable_six_strip_le_of_mem_shift_right {m k1 k2 : ℕ} {sq : Finset (Fin m × Fin k2)}
    {p : Fin m × Fin (k1 + k2)} (hp : p ∈ rectangle_tileable_six_strip_shift_right k1 sq) : k1 ≤ p.2.val := by
  simp only [rectangle_tileable_six_strip_shift_right, mem_image] at hp
  rcases hp with ⟨q, _, rfl⟩
  simp only [Fin.val_natAdd]
  omega

lemma rectangle_tileable_six_strip_mem_shift_left_iff {m k1 k2 : ℕ} {sq : Finset (Fin m × Fin k1)}
    {p : Fin m × Fin (k1 + k2)} (hp : p.2.val < k1) :
    p ∈ rectangle_tileable_six_strip_shift_left k2 sq ↔ (p.1, (⟨p.2.val, hp⟩ : Fin k1)) ∈ sq := by
  simp only [rectangle_tileable_six_strip_shift_left, mem_image]
  constructor
  · rintro ⟨q, hq, heq⟩
    have heq1 : q.1 = p.1 := congrArg Prod.fst heq
    have heq2 : Fin.castAdd k2 q.2 = p.2 := congrArg Prod.snd heq
    have heq3 : q.2 = (⟨p.2.val, hp⟩ : Fin k1) := by
      ext
      rw [← Fin.val_castAdd k2, heq2]
    have : q = (p.1, ⟨p.2.val, hp⟩) := Prod.ext heq1 heq3
    rwa [this] at hq
  · intro hq
    refine ⟨(p.1, ⟨p.2.val, hp⟩), hq, ?_⟩
    apply Prod.ext
    · rfl
    · ext
      exact Fin.val_castAdd k2 ⟨p.2.val, hp⟩

lemma rectangle_tileable_six_strip_mem_shift_right_iff {m k1 k2 : ℕ} {sq : Finset (Fin m × Fin k2)}
    {p : Fin m × Fin (k1 + k2)} (hp : k1 ≤ p.2.val) :
    p ∈ rectangle_tileable_six_strip_shift_right k1 sq ↔ (p.1, (⟨p.2.val - k1, by omega⟩ : Fin k2)) ∈ sq := by
  have hp2 : p.2.val - k1 < k2 := by omega
  simp only [rectangle_tileable_six_strip_shift_right, mem_image]
  constructor
  · rintro ⟨q, hq, heq⟩
    have heq1 : q.1 = p.1 := congrArg Prod.fst heq
    have heq2 : Fin.natAdd k1 q.2 = p.2 := congrArg Prod.snd heq
    have heq3 : q.2 = (⟨p.2.val - k1, hp2⟩ : Fin k2) := by
      ext
      have := congrArg Fin.val heq2
      simp only [Fin.val_natAdd] at this
      dsimp
      omega
    have : q = (p.1, ⟨p.2.val - k1, hp2⟩) := Prod.ext heq1 heq3
    rwa [this] at hq
  · intro hq
    refine ⟨(p.1, ⟨p.2.val - k1, hp2⟩), hq, ?_⟩
    apply Prod.ext
    · rfl
    · ext
      simp only [Fin.val_natAdd]
      omega

theorem rectangle_tileable_six_strip_add (A : Set ℕ) (m k1 k2 : ℕ)
    (h1 : rectangle_tileable A m k1) (h2 : rectangle_tileable A m k2) :
    rectangle_tileable A m (k1 + k2) := by
  rcases h1 with ⟨P1, hP1_sq, hP1_part⟩
  rcases h2 with ⟨P2, hP2_sq, hP2_part⟩
  let P := P1.image (rectangle_tileable_six_strip_shift_left k2) ∪
           P2.image (rectangle_tileable_six_strip_shift_right k1)
  refine ⟨P, ?_, ?_⟩
  · intro sq hsq
    simp only [P, mem_union, mem_image] at hsq
    rcases hsq with ⟨sq1, hsq1, rfl⟩ | ⟨sq2, hsq2, rfl⟩
    · rcases hP1_sq sq1 hsq1 with ⟨s, hsA, hs_pos, r, c, hr, hc, rfl⟩
      refine ⟨s, hsA, hs_pos, r, c, hr, by omega, rectangle_tileable_six_strip_shift_left_eq hc _ rfl⟩
    · rcases hP2_sq sq2 hsq2 with ⟨s, hsA, hs_pos, r, c, hr, hc, rfl⟩
      refine ⟨s, hsA, hs_pos, r, k1 + c, hr, by omega, rectangle_tileable_six_strip_shift_right_eq hc _ rfl⟩
  · intro p
    by_cases hp : p.2.val < k1
    · rcases hP1_part (p.1, ⟨p.2.val, hp⟩) with ⟨sq1, ⟨hsq1_in, hsq1_mem⟩, hsq1_uniq⟩
      refine ⟨rectangle_tileable_six_strip_shift_left k2 sq1, ⟨?_, ?_⟩, ?_⟩
      · simp only [P, mem_union, mem_image]
        left; exact ⟨sq1, hsq1_in, rfl⟩
      · rw [rectangle_tileable_six_strip_mem_shift_left_iff hp]; exact hsq1_mem
      · intro sq ⟨hsq_in, hsq_mem⟩
        simp only [P, mem_union, mem_image] at hsq_in
        rcases hsq_in with ⟨sq1', hsq1'_in, rfl⟩ | ⟨sq2', _, rfl⟩
        · rw [rectangle_tileable_six_strip_mem_shift_left_iff hp] at hsq_mem
          rw [hsq1_uniq sq1' ⟨hsq1'_in, hsq_mem⟩]
        · have := rectangle_tileable_six_strip_le_of_mem_shift_right hsq_mem
          omega
    · have hp_ge : k1 ≤ p.2.val := by omega
      have hp2 : p.2.val - k1 < k2 := by omega
      rcases hP2_part (p.1, ⟨p.2.val - k1, hp2⟩) with ⟨sq2, ⟨hsq2_in, hsq2_mem⟩, hsq2_uniq⟩
      refine ⟨rectangle_tileable_six_strip_shift_right k1 sq2, ⟨?_, ?_⟩, ?_⟩
      · simp only [P, mem_union, mem_image]
        right; exact ⟨sq2, hsq2_in, rfl⟩
      · rw [rectangle_tileable_six_strip_mem_shift_right_iff hp_ge]; exact hsq2_mem
      · intro sq ⟨hsq_in, hsq_mem⟩
        simp only [P, mem_union, mem_image] at hsq_in
        rcases hsq_in with ⟨sq1', _, rfl⟩ | ⟨sq2', hsq2'_in, rfl⟩
        · have := rectangle_tileable_six_strip_lt_of_mem_shift_left hsq_mem
          omega
        · rw [rectangle_tileable_six_strip_mem_shift_right_iff hp_ge] at hsq_mem
          rw [hsq2_uniq sq2' ⟨hsq2'_in, hsq_mem⟩]

/-- Every 6 by k rectangle with k ≥ 2 can be tiled by squares of side lengths 2 and 3. -/
theorem rectangle_tileable_six_strip (k : ℕ) (hk : 2 ≤ k) :
    rectangle_tileable {2, 3} 6 k := by
  induction' k using Nat.strong_induction_on with k ih
  rcases eq_or_ne k 2 with rfl | hk2
  · exact rectangle_tileable_six_strip_two
  rcases eq_or_ne k 3 with rfl | hk3
  · exact rectangle_tileable_six_strip_three
  have hk_sub : 2 ≤ k - 2 := by omega
  have hk_lt : k - 2 < k := by omega
  have ih_sub := ih (k - 2) hk_lt hk_sub
  have h_add := rectangle_tileable_six_strip_add {2, 3} 6 (k - 2) 2 ih_sub rectangle_tileable_six_strip_two
  have heq : k - 2 + 2 = k := by omega
  rwa [heq] at h_add

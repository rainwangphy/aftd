import AFTD.Prelude

/-!
# balanced_chain_three_cursor_obstruction

Topic: combinatorics   Node: fd6a519d53b7

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

For the prefix height function of the six successive runs of signs of lengths 12,8,6,8,11,13 starting positive, there is no sequence of triples 0 ≤ i ≤ j ≤ k ≤ 58 at times 2 through 56 with i+k−j starting at most 2 and ending at least 56, i and k nondecreasing and j nonincreasing, each changing by at most one per step, and |H(i)+H(k)−H(j)| ≤ 1 throughout.
-/

namespace BalancedCursor

set_option maxHeartbeats 1200000

private structure Terrain (x y : ℕ) : Prop where
  top : y ≤ 13
  low : x ≤ 12 → y = x
  floor : 12 ≤ x → x ≤ 26 → 4 ≤ y
  middle : 20 ≤ x → x ≤ 34 → y ≤ 10
  valley : x = 20 → y = 4
  bump : x = 26 → y = 10
  climb : 34 ≤ x → x ≤ 45 → y+32 = x
  descent : 45 ≤ x → y+x = 58
  high : y ≥ 12 → x = 12 ∨ 44 ≤ x
  near : x ≤ 45 → y ≤ 1 → x ≤ 1

private theorem terrain (x y : ℕ) (hx : x ≤ 58) (h : y =
    if x ≤ 12 then x else if x ≤ 20 then 24-x else if x ≤ 26 then x-16
    else if x ≤ 34 then 36-x else if x ≤ 45 then x-32 else 58-x) : Terrain x y := by
  split_ifs at h <;> constructor <;> omega

-- While the first cursor is still at zero, the middle cursor cannot traverse
-- the peak at 26 and the valley at 20 while the last cursor climbs to 45.
private def Early (i j k : ℕ) : Prop :=
  i = 0 → 34 ≤ k → k ≤ 45 → 12 ≤ j → 20 < j ∧ (j ≤ 26 → 41 ≤ k)

private def Late (i j k : ℕ) : Prop :=
  i < 26 ∧ 20 < j ∧
  (j ≤ 34 → i < 12 ∧ 55 ≤ k ∧ (j ≤ 26 → 6 ≤ i)) ∧
  (12 ≤ i → 56 ≤ k ∧ j ≤ 47) ∧
  (20 ≤ i → j ≤ 39)

private theorem early_step {i j k a b c x y z : ℕ} (he : Early i j k)
    (hi : i ≤ a) (hj : b ≤ j) (hj' : j ≤ b+1) (hk : k ≤ c) (hk' : c ≤ k+1)
    (A : Terrain a x) (B : Terrain b y) (C : Terrain c z)
    (h₁ : x+z ≤ y+1) (h₂ : y ≤ x+z+1) : Early a b c := by
  intro h0 hc hd hb
  have := A.low (by omega)
  have := C.climb hc hd
  by_cases h : c = 34
  · have h' : 26 < b := by
      by_contra! hle
      have := B.floor hb hle
      omega
    omega
  obtain ⟨hp,hq⟩ := he (by omega) (by omega) (by omega) (by omega)
  have ht : b ≤ 26 → 41 ≤ c := by
    intro hle
    by_cases h' : b = 26
    · have := B.bump h'
      omega
    · exact (hq (by omega)).trans hk
  have hn : 20 < b := by
    by_contra! hle
    have := B.valley (by omega)
    have := ht (by omega)
    omega
  exact ⟨hn,ht⟩

private theorem summit {a b c x y z : ℕ} (he : Early a b c)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c = 45)
    (A : Terrain a x) (B : Terrain b y) (C : Terrain c z)
    (h₁ : x+z ≤ y+1) : Late a b c := by
  have := C.descent (by omega)
  have := B.top
  have ha := A.near (by omega) (by omega)
  have := A.low (by omega)
  rcases B.high (by omega) with h | h
  · have := B.low (by omega)
    have := (he (by omega) (by omega) (by omega) (by omega)).1
    omega
  · unfold Late
    omega

-- After the last cursor reaches 45, its height only decreases. Crossing
-- j=34 before i=12 blocks j=20. Crossing i=12 first instead blocks i=26.
private theorem late_step {i j k a b c x y z : ℕ} (hl : Late i j k)
    (hi : i ≤ a) (hi' : a ≤ i+1) (hj : b ≤ j) (hj' : j ≤ b+1)
    (hk : k ≤ c) (hc : 45 ≤ c)
    (A : Terrain a x) (B : Terrain b y) (C : Terrain c z)
    (h₁ : x+z ≤ y+1) (h₂ : y ≤ x+z+1) : Late a b c := by
  obtain ⟨hm,hn,h34,h12,h20⟩ := hl
  have hz := C.descent hc
  have ba : 20 ≤ b := by omega
  have aa : a ≤ 26 := by omega
  have hb : b ≤ 34 → a < 12 ∧ 55 ≤ c ∧ (b ≤ 26 → 6 ≤ a) := by
    intro hb
    by_cases e : b = 34
    · have := B.climb (by omega) (by omega)
      have := A.floor
      omega
    · obtain ⟨ha,hd,hp⟩ := h34 (by omega)
      have hx := A.low (by omega)
      have := B.middle ba hb
      refine ⟨by omega, by omega, ?_⟩
      intro hle
      by_cases g : b = 26
      · have := B.bump g
        omega
      · exact (hp (by omega)).trans hi
  have h20b : 20 < b := by
    by_contra! hle
    obtain ⟨ha,_,hp⟩ := hb (by omega)
    have := hp (by omega)
    have := A.low (by omega)
    have := B.valley (by omega)
    omega
  have ha : 12 ≤ a → 56 ≤ c ∧ b ≤ 47 := by
    intro h
    by_cases e : a = 12
    · have := A.low (by omega)
      have := B.top
      have := B.descent
      omega
    · have := h12 (by omega)
      omega
  have ha' : 20 ≤ a → b ≤ 39 := by
    intro h
    by_cases e : a = 20
    · have := A.valley e
      have := ha (by omega)
      have := B.climb
      have := B.descent
      omega
    · exact hj.trans (h20 (by omega))
  have hd : a < 26 := by
    by_contra! h
    have := A.bump (by omega)
    have := ha' (by omega)
    have := B.climb (by omega) (by omega)
    omega
  exact ⟨hd, h20b, hb, ha, ha'⟩

end BalancedCursor

open BalancedCursor in

theorem balanced_chain_three_cursor_obstruction (H : ℕ → ℕ)
    (hH : ∀ a ≤ 58, H a =
      if a ≤ 12 then a else if a ≤ 20 then 24-a else if a ≤ 26 then a-16
      else if a ≤ 34 then 36-a else if a ≤ 45 then a-32 else 58-a)
    (i j k : ℕ → ℕ)
    (bounds : ∀ t, 2 ≤ t → t ≤ 56 → i t ≤ j t ∧ j t ≤ k t ∧ k t ≤ 58)
    (start : i 2 + k 2 ≤ j 2 + 2)
    (finish : j 56 + 56 ≤ i 56 + k 56)
    (steps : ∀ t, 2 ≤ t → t < 56 →
      i t ≤ i (t+1) ∧ i (t+1) ≤ i t+1 ∧
      j (t+1) ≤ j t ∧ j t ≤ j (t+1)+1 ∧
      k t ≤ k (t+1) ∧ k (t+1) ≤ k t+1)
    (bal : ∀ t, 2 ≤ t → t ≤ 56 → H (i t) + H (k t) ≤ H (j t) + 1 ∧
      H (j t) ≤ H (i t) + H (k t) + 1) : False := by
  have inv (t : ℕ) (lo : 2 ≤ t) (ht : t ≤ 56) : Early (i t) (j t) (k t) ∧
      (45 ≤ k t → Late (i t) (j t) (k t)) := by
    induction t, lo using Nat.le_induction with
    | base =>
      have := bounds 2 le_rfl ht
      unfold Early Late
      omega
    | succ t lo ih =>
      obtain ⟨he,hl⟩ := ih (by omega)
      obtain ⟨hij,hjk,hk⟩ := bounds (t+1) (by omega) ht
      obtain ⟨hi,hi',hj,hj',hk₀,hk'⟩ := steps t lo ht
      obtain ⟨h₁,h₂⟩ := bal (t+1) (by omega) ht
      have A := terrain _ _ (hij.trans (hjk.trans hk)) (hH _ (hij.trans (hjk.trans hk)))
      have B := terrain _ _ (hjk.trans hk) (hH _ (hjk.trans hk))
      have C := terrain _ _ hk (hH _ hk)
      have he' := early_step he hi hj hj' hk₀ hk' A B C h₁ h₂
      refine ⟨he', fun hc => ?_⟩
      by_cases hp : 45 ≤ k t
      · exact late_step (hl hp) hi hi' hj hj' hk₀ hc A B C h₁ h₂
      · exact summit he' hij hjk (by omega) A B C h₁
  have := bounds 56 (by omega) le_rfl
  have hend := (inv 56 (by omega) le_rfl).2 (by omega)
  unfold Late at hend
  omega

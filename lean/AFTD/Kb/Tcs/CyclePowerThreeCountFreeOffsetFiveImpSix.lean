import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_three_count_free_offset_five_imp_six

Topic: combinatorics   Node: b941a5014130

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-10); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then every class that contains the offset 5 contains the offset 6.
-/

theorem cycle_power_three_count_free_offset_five_imp_six (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (h5 : x p 5 = true) : x p 6 = true := by
  have hp1 := fun (r : ℤ) (b : ℕ) (hb : b < 2^1) =>
    cycle_power_dyadic_tight_class_parent 3 1 (by norm_num) (by norm_num) (x r) (htight r) b hb
  have hp2 := fun (r : ℤ) (b : ℕ) (hb : b < 2^2) =>
    cycle_power_dyadic_tight_class_parent 3 2 (by norm_num) (by norm_num) (x r) (htight r) b hb
  have up1 : ∀ r, x r 1 = true → x r 7 = true := fun r h => by
    have := (hp1 r 1 (by norm_num)).2 (by norm_num) h; norm_num at this; exact this
  have dn6 : ∀ r, x r 6 = true → x r 0 = true := fun r h => by
    exact (hp1 r 0 (by norm_num)).1 (by norm_num) (by norm_num; exact h)
  have up2 : ∀ r, x r 2 = true → x r 6 = true := fun r h => by
    have := (hp2 r 2 (by norm_num)).2 (by norm_num) h; norm_num at this; exact this
  have up3 : ∀ r, x r 3 = true → x r 7 = true := fun r h => by
    have := (hp2 r 3 (by norm_num)).2 (by norm_num) h; norm_num at this; exact this
  have dn4 : ∀ r, x r 4 = true → x r 0 = true := fun r h => by
    exact (hp2 r 0 (by norm_num)).1 (by norm_num) (by norm_num; exact h)
  have dn5 : ∀ r, x r 5 = true → x r 1 = true := fun r h => by
    exact (hp2 r 1 (by norm_num)).1 (by norm_num) (by norm_num; exact h)
  have own := rt1h_own 3 x hexact
  have M : ∀ r, x r 5 = true → x r 6 = false →
      (x (r+1) 5 = true ∧ x (r+1) 6 = false) ∧ x (r+1) 4 = false ∧ x (r-2) 3 = false ∧
        x (r-1) 2 = false := by
    intro r g5 g6
    have g1 := dn5 r g5
    have g7 := up1 r g1
    have A : x (r+1) 4 = false := by
      by_contra hne
      have h4 : x (r+1) 4 = true := by simpa using hne
      have := own 2 (by norm_num) (r+1) r 0 4 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) (dn4 _ h4) h4 g1 g5
      omega
    have B : x (r-1) 2 = false := by
      by_contra hne
      have h2 : x (r-1) 2 = true := by simpa using hne
      have := own 2 (by norm_num) (r-1) r 2 6 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) h2 (up2 _ h2) g1 g5
      omega
    have C : x (r-2) 3 = false := by
      by_contra hne
      have h3 : x (r-2) 3 = true := by simpa using hne
      have := own 2 (by norm_num) (r-2) r 3 7 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) h3 (up3 _ h3) g1 g5
      omega
    have Dd : x (r+1) 6 = false := by
      by_contra hne
      have h6 : x (r+1) 6 = true := by simpa using hne
      have := own 1 (by norm_num) (r+1) r 0 6 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) (dn6 _ h6) h6 g1 g7
      omega
    refine ⟨⟨?_, Dd⟩, A, C, B⟩
    obtain ⟨a, ha, hx1, hx2⟩ := hcover 5 (by norm_num) (by norm_num) (r+1)
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by norm_num at ha; omega
    rcases ha' with rfl | rfl | rfl
    · rw [show r + 1 - ((0:ℕ):ℤ) = r + 1 by omega] at hx2
      rwa [show (0:ℕ) + 5 = 5 by norm_num] at hx2
    · rw [show r + 1 - ((1:ℕ):ℤ) = r by omega, show (1:ℕ) + 5 = 6 by norm_num, g6] at hx2
      exact absurd hx2 (by simp)
    · rw [show r + 1 - ((2:ℕ):ℤ) = r - 1 by omega, B] at hx1; exact absurd hx1 (by simp)
  by_contra hne
  have h6 : x p 6 = false := by simpa using hne
  have Qn : ∀ n : ℕ, x (p + (n:ℤ)) 5 = true ∧ x (p + (n:ℤ)) 6 = false := by
    intro n
    induction n with
    | zero => simpa using ⟨h5, h6⟩
    | succ n ih =>
      have := (M _ ih.1 ih.2).1
      rwa [show p + (n:ℤ) + 1 = p + ((n+1 : ℕ):ℤ) by push_cast; ring] at this
  have Qz : ∀ r : ℤ, p ≤ r → x r 5 = true ∧ x r 6 = false := by
    intro r hr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r = p + (n:ℤ) := ⟨(r - p).toNat, by omega⟩
    rw [hn]; exact Qn n
  have G4 : ∀ r : ℤ, p + 1 ≤ r → x r 4 = false := by
    intro r hr
    have := (M (r-1) (Qz _ (by omega)).1 (Qz _ (by omega)).2).2.1
    rwa [show r - 1 + 1 = r by ring] at this
  have G3 : ∀ r : ℤ, p - 2 ≤ r → x r 3 = false := by
    intro r hr
    have := (M (r+2) (Qz _ (by omega)).1 (Qz _ (by omega)).2).2.2.1
    rwa [show r + 2 - 2 = r by ring] at this
  have G2 : ∀ r : ℤ, p - 1 ≤ r → x r 2 = false := by
    intro r hr
    have := (M (r+1) (Qz _ (by omega)).1 (Qz _ (by omega)).2).2.2.2
    rwa [show r + 1 - 1 = r by ring] at this
  obtain ⟨a, ha, hx1, hx2⟩ := hcover 3 (by norm_num) (by norm_num) (p+5)
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by norm_num at ha; omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl
  · rw [show (0:ℕ) + 3 = 3 by norm_num, G3 _ (by omega)] at hx2; exact absurd hx2 (by simp)
  · rw [show (1:ℕ) + 3 = 4 by norm_num, G4 _ (by omega)] at hx2; exact absurd hx2 (by simp)
  · rw [G2 _ (by omega)] at hx1; exact absurd hx1 (by simp)
  · rw [G3 _ (by omega)] at hx1; exact absurd hx1 (by simp)
  · rw [G4 _ (by omega)] at hx1; exact absurd hx1 (by simp)

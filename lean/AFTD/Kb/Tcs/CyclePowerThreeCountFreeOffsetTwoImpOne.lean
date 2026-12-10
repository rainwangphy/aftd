import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_three_count_free_offset_two_imp_one

Topic: combinatorics   Node: 5665f9a63d2e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-10); no claim about the open problem itself.

Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3, D = 8 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < 3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+8-2^i); covered: for 1 <= d < 8 and every v some a < 8-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Then every class that contains the offset 2 contains the offset 1.
-/

theorem cycle_power_three_count_free_offset_two_imp_one (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (h2 : x p 2 = true) : x p 1 = true := by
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
  -- twin shift: a class with 2 and without 1 has the same kind of class one root to its left
  have L : ∀ r, x r 2 = true → x r 1 = false →
      (x (r-1) 2 = true ∧ x (r-1) 1 = false) ∧ x (r-1) 3 = false ∧ x (r+2) 4 = false := by
    intro r g2 g1
    have g6 := up2 r g2
    have A : x (r+1) 5 = false := by
      by_contra hne
      have h5 : x (r+1) 5 = true := by simpa using hne
      have := own 2 (by norm_num) (r+1) r 1 5 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) (dn5 _ h5) h5 g2 g6
      omega
    have B : x (r-1) 3 = false := by
      by_contra hne
      have h3 : x (r-1) 3 = true := by simpa using hne
      have := own 2 (by norm_num) (r-1) r 3 7 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) h3 (up3 _ h3) g2 g6
      omega
    have C : x (r+2) 4 = false := by
      by_contra hne
      have h4 : x (r+2) 4 = true := by simpa using hne
      have := own 2 (by norm_num) (r+2) r 0 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) (dn4 _ h4) h4 g2 g6
      omega
    have Dd : x (r-1) 1 = false := by
      by_contra hne
      have h1 : x (r-1) 1 = true := by simpa using hne
      have := own 1 (by norm_num) (r-1) r 1 7 0 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; ring) h1 (up1 _ h1) (dn6 _ g6) g6
      omega
    refine ⟨⟨?_, Dd⟩, B, C⟩
    obtain ⟨a, ha, hx1, hx2⟩ := hcover 5 (by norm_num) (by norm_num) (r+1)
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by norm_num at ha; omega
    rcases ha' with rfl | rfl | rfl
    · rw [show r + 1 - ((0:ℕ):ℤ) = r + 1 by omega] at hx2
      rw [show (0:ℕ) + 5 = 5 by norm_num, A] at hx2; exact absurd hx2 (by simp)
    · rw [show r + 1 - ((1:ℕ):ℤ) = r by omega, g1] at hx1; exact absurd hx1 (by simp)
    · rw [show r + 1 - ((2:ℕ):ℤ) = r - 1 by omega] at hx1; exact hx1
  by_contra hne
  have h1 : x p 1 = false := by simpa using hne
  have Pn : ∀ n : ℕ, x (p - (n:ℤ)) 2 = true ∧ x (p - (n:ℤ)) 1 = false := by
    intro n
    induction n with
    | zero => simpa using ⟨h2, h1⟩
    | succ n ih =>
      have := (L _ ih.1 ih.2).1
      rwa [show p - (n:ℤ) - 1 = p - ((n+1 : ℕ):ℤ) by push_cast; ring] at this
  have Pz : ∀ r : ℤ, r ≤ p → x r 2 = true ∧ x r 1 = false := by
    intro r hr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r = p - (n:ℤ) := ⟨(p - r).toNat, by omega⟩
    rw [hn]; exact Pn n
  have G3 : ∀ r : ℤ, r ≤ p - 1 → x r 3 = false := by
    intro r hr
    have := (L (r+1) (Pz _ (by omega)).1 (Pz _ (by omega)).2).2.1
    rwa [show r + 1 - 1 = r by ring] at this
  have G4 : ∀ r : ℤ, r ≤ p + 2 → x r 4 = false := by
    intro r hr
    have := (L (r-2) (Pz _ (by omega)).1 (Pz _ (by omega)).2).2.2
    rwa [show r - 2 + 2 = r by ring] at this
  obtain ⟨a, ha, hx1, hx2⟩ := hcover 3 (by norm_num) (by norm_num) (p-1)
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by norm_num at ha; omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl
  · rw [show (0:ℕ) + 3 = 3 by norm_num, G3 _ (by omega)] at hx2; exact absurd hx2 (by simp)
  · rw [(Pz _ (by omega)).2] at hx1; exact absurd hx1 (by simp)
  · have := dn5 _ (by rwa [show (2:ℕ) + 3 = 5 by norm_num] at hx2)
    rw [(Pz _ (by omega)).2] at this; exact absurd this (by simp)
  · rw [G3 _ (by omega)] at hx1; exact absurd hx1 (by simp)
  · rw [G4 _ (by omega)] at hx1; exact absurd hx1 (by simp)

import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeOffsetTwoImpOne
import AFTD.Kb.Tcs.CyclePowerThreeCountFreeOffsetFiveImpSix

/-!
# cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_exponent_three

Topic: combinatorics   Node: a8d994dc151f

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Conjecture (base case of the fold induction, exponent 3, D = 8). Let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent 3 (no vertex-count hypothesis) in which every class with an offset in [3, 5) contains [0, 2) and [6, 8) or is exactly {0, 3, 4, 7}. Then every class with an offset in [2, 6) contains [0, 2) and [6, 8) or is exactly {0, 3, 4, 7}.
-/

-- none

theorem cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_exponent_three (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight 3 (x p) =
      (Finset.range (2^3)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < 3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^3-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^3 → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^3-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3 ≤ a → a < 5 → x p a = true →
      (∀ i < 2, x p i = true ∧ x p (i + 6) = true) ∨
      (∀ b < 8, x p b = (decide (b < 1) || (decide (3 ≤ b) && decide (b < 5)) || decide (7 ≤ b)))) :
    ∀ (p : ℤ) (a : ℕ), 2 ≤ a → a < 6 → x p a = true →
      (∀ i < 2, x p i = true ∧ x p (i + 6) = true) ∨
      (∀ b < 8, x p b = (decide (b < 1) || (decide (3 ≤ b) && decide (b < 5)) || decide (7 ≤ b))) := by
  intro p a ha0 ha1 hxa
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
  have dn5 : ∀ r, x r 5 = true → x r 1 = true := fun r h => by
    exact (hp2 r 1 (by norm_num)).1 (by norm_num) (by norm_num; exact h)
  have key : ∀ (h1 : x p 1 = true) (h6 : x p 6 = true),
      ∀ i < 2, x p i = true ∧ x p (i + 6) = true := by
    intro h1 h6 i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact ⟨dn6 p h6, h6⟩
    · exact ⟨h1, up1 p h1⟩
  have ha' : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases ha' with rfl | rfl | rfl | rfl
  · exact Or.inl (key (cycle_power_three_count_free_offset_two_imp_one x htight hexact hcover p hxa) (up2 p hxa))
  · exact hinner p 3 (by norm_num) (by norm_num) hxa
  · exact hinner p 4 (by norm_num) (by norm_num) hxa
  · exact Or.inl (key (dn5 p hxa) (cycle_power_three_count_free_offset_five_imp_six x htight hexact hcover p hxa))

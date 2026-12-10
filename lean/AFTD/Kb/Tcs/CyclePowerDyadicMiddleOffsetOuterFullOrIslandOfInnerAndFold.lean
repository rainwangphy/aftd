import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetFoldReduction
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsOuterFull
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetFoldIslandImpossible
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight

/-!
# cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_and_fold

Topic: combinatorics   Node: 28a522d6effe

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Conjecture (fold induction step of the outer-fullness leaf). Let G = 2^(j+1) and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G), and (hfold) the fold y p a = x p a || x p (a + 4G) has the same property one exponent lower for offsets in [G, 3G). Then every class with an offset in [2G, 6G) contains [0, 2G) and [6G, 8G) completely or is exactly the island.
-/

-- none

theorem cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner_and_fold (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))) :
    ∀ (p : ℤ) (a : ℕ), 2^(j+2) ≤ a → a < 3*2^(j+2) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))) := by
  intro p a ha0 ha1 hxa
  rcases cycle_power_dyadic_middle_offset_fold_reduction j x hinner hfold p a ha0 ha1 hxa with h | ⟨hno, he⟩ | ⟨hno, hi⟩
  · exact h
  · exact Or.inl (cycle_power_dyadic_middle_offset_outer_eighths_outer_full j x htight hexact hcover hinner hfold p a ha0 ha1 hxa hno he)
  · exact (cycle_power_dyadic_middle_offset_fold_island_impossible j x htight hexact hcover hinner hfold p a ha0 ha1 hxa hno hi).elim

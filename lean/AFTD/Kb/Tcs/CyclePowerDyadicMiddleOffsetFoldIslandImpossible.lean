import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetFoldIslandThirdNeighbourNoMiddle
import AFTD.Kb.Tcs.CyclePowerDyadicFoldIslandThirdNeighbourOuterEighthsFalse
import AFTD.Kb.Tcs.CyclePowerDyadicFoldIslandThirdNeighbourLastLow

/-!
# cycle_power_dyadic_middle_offset_fold_island_impossible

Topic: combinatorics   Node: bca0fc5ac00f

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Conjecture (fold-island case of the fold step is empty). Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G); and (hfold) the fold y p a = x p a || x p (a + 4G) has the property one exponent lower: every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). Let the class x p contain an offset a in [2G, 6G) and no offset in [3G, 5G). Then the fold y p of x p is not exactly the fold island [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G).
-/

-- none

theorem cycle_power_dyadic_middle_offset_fold_island_impossible (j : ℕ) (x : ℤ → ℕ → Bool)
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
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+2)) (hxa : x p a = true)
    (hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false)
    (hisl : ∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
      (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    False := by
  have nm := cycle_power_dyadic_middle_offset_fold_island_third_neighbour_no_middle j x htight hexact
    hcover hinner hfold p hno hisl
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have e4 : (2:ℕ)^(j+4) = 16*2^j := by ring
  have hpos : 0 < 2^j := by positivity
  have hp3 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+3) →
      (b < 2^(j+2) → x r (b + 2^(j+4) - 2^(j+3)) = true → x r b = true) ∧
      (2^(j+2) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+3)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega) (by omega) (x r) (htight r) b h
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2^j := ⟨_, rfl⟩
  rw [← hH] at e1 e2 e3 e4 hpos hisl
  have P3up : ∀ (r : ℤ) (b : ℕ), 4*H ≤ b → b < 8*H → x r b = true → x r (b + 8*H) = true := by
    intro r b hb1 hb2 hx
    have := (hp3 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+3) = b + 8*H by omega] at this
  have P3dn : ∀ (r : ℤ) (b : ℕ), b < 4*H → x r (b + 8*H) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp3 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+3) = b + 8*H by omega])
  have hv : ∀ b < 8*H, (x p b || x p (b + 8*H)) = (decide (b < H) ||
      (decide (3*H ≤ b) && decide (b < 5*H)) || decide (7*H ≤ b)) := by
    intro b hb
    have := hisl b (by omega)
    rw [e3] at this; exact this
  have ftrue : ∀ b < 8*H, ((b < H ∨ (3*H ≤ b ∧ b < 5*H)) ∨ 7*H ≤ b) →
      x p b = true ∨ x p (b + 8*H) = true := by
    intro b hb hc
    have := hv b hb
    have key : (decide (b < H) || (decide (3*H ≤ b) && decide (b < 5*H)) || decide (7*H ≤ b)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hc
    rw [key] at this
    exact (Bool.or_eq_true _ _).mp this
  have ffalse : ∀ b < 8*H, H ≤ b → (b < 3*H ∨ 5*H ≤ b) → b < 7*H →
      x p b = false ∧ x p (b + 8*H) = false := by
    intro b hb h1 h2 h3
    have := hv b hb
    have key : (decide (b < H) || (decide (3*H ≤ b) && decide (b < 5*H)) || decide (7*H ≤ b)) = false := by
      rw [decide_eq_false (by omega : ¬ b < H), decide_eq_false (by omega : ¬ 7*H ≤ b)]
      rcases h2 with h | h
      · rw [decide_eq_false (by omega : ¬ 3*H ≤ b)]; rfl
      · rw [decide_eq_false (by omega : ¬ b < 5*H)]; simp
    rw [key] at this
    exact (Bool.or_eq_false_iff).mp this
  have cB0 : ∀ a < H, x p a = true := by
    intro a ha
    rcases ftrue a (by omega) (Or.inl (Or.inl ha)) with h | h
    · exact h
    · rw [hno (a + 8*H) (by omega) (by omega)] at h; exact absurd h (by simp)
  have c3 : x p (3*H) = true := by
    rcases ftrue (3*H) (by omega) (Or.inl (Or.inr ⟨le_refl _, by omega⟩)) with h | h
    · exact h
    · exact P3dn p (3*H) (by omega) h
  have c4 : x p (4*H - 1) = true := by
    rcases ftrue (4*H - 1) (by omega) (Or.inl (Or.inr ⟨by omega, by omega⟩)) with h | h
    · exact h
    · exact P3dn p (4*H - 1) (by omega) h
  have c15 : x p (15*H) = true := by
    rcases ftrue (7*H) (by omega) (Or.inr (le_refl _)) with h | h
    · rw [hno (7*H) (by omega) (by omega)] at h; exact absurd h (by simp)
    · rwa [show 7*H + 8*H = 15*H by omega] at h
  have c12 : x p (12*H) = true := by
    rcases ftrue (4*H) (by omega) (Or.inl (Or.inr ⟨by omega, by omega⟩)) with h | h
    · have := P3up p (4*H) (by omega) (by omega) h
      rwa [show 4*H + 8*H = 12*H by omega] at this
    · rwa [show 4*H + 8*H = 12*H by omega] at h
  have c14 : x p (14*H) = false := by
    have := (ffalse (6*H) (by omega) (by omega) (Or.inr (by omega)) (by omega)).2
    rwa [show 6*H + 8*H = 14*H by omega] at this
  have cno : ∀ w, H ≤ w → w < 3*H → x p w = false := fun w h1 h2 =>
    (ffalse w (by omega) h1 (Or.inl h2) (by omega)).1
  subst hH
  have hRl := cycle_power_dyadic_fold_island_third_neighbour_last_low j x htight hexact hcover p
    cB0 c3 c4 c15 cno
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = p + ((3*2^j : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hR] at hRl nm
  have hR11 : x R (11*2^j) = false := nm _ (by omega) (by omega)
  rcases hfold R (6*2^j - 1) (by omega) (by omega)
      (by rw [show 6*2^j - 1 + 2^(j+3) = 14*2^j - 1 by omega, hRl]; simp) with hF | hJ
  · refine cycle_power_dyadic_fold_island_third_neighbour_outer_eighths_false j x htight hexact hcover p
      c3 c12 c15 c14 ?_ (by rw [← hR]; exact hR11)
    rw [← hR]
    intro i hi
    obtain ⟨f1, f2⟩ := hF i hi
    constructor
    · rcases (Bool.or_eq_true _ _).mp f1 with h | h
      · exact h
      · rw [nm _ (by omega) (by omega)] at h; exact absurd h (by simp)
    · rcases (Bool.or_eq_true _ _).mp f2 with h | h
      · rw [nm _ (by omega) (by omega)] at h; exact absurd h (by simp)
      · rwa [show i + 3*2^(j+1) + 2^(j+3) = i + 14*2^j by omega] at h
  · have := hJ (6*2^j - 1) (by omega)
    rw [show 6*2^j - 1 + 2^(j+3) = 14*2^j - 1 by omega, hRl,
      decide_eq_false (by omega : ¬ 6*2^j - 1 < 2^j),
      decide_eq_false (by omega : ¬ 6*2^j - 1 < 5*2^j),
      decide_eq_false (by omega : ¬ 7*2^j ≤ 6*2^j - 1)] at this
    simp at this

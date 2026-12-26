import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseControlledSigning

/-!
# prefix_two_sparse_from_weighted_stars

Topic: combinatorics   Node: 6a9d2935325e

Provenance: helper lemma. OP-4561. Reduction to the weighted star case of the one-sided interval parameter in arXiv:2202.02217 section 4. Assign each column to its chosen center and reweight the incidences at each leaf.

Assume the one-sided interval signing property with nonnegative bound G on all stars with independent center and leaf endpoint magnitudes between 0 and 1/2. For n real vectors of dimension d with entries of absolute value at most 1, fix distinct center and leaf labels p(t) and e(t) for each vector outside which all entries are zero. Let c be a nonnegative d by d real matrix with column sums at most D, and suppose the leaf magnitude at t is at most c(p(t),e(t)). Then there are signs with all absolute coordinate prefixes at most 1+2G(1+D).
-/

theorem prefix_two_sparse_from_weighted_stars (G D : ℝ) (hG : 0 ≤ G)
    (hstar : ∀ (d n : ℕ) (e : Fin n → Fin d) (a b : Fin n → ℝ),
      (∀ t, (0 ≤ a t ∧ a t ≤ 1/2) ∧ (0 ≤ b t ∧ b t ≤ 1/2)) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), s t * a t) ≤ G ∧
          ∀ i : Fin d, (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if e t = i then -(s t * b t) else 0) ≤ G)
    (d n : ℕ) (p e : Fin n → Fin d) (hne : ∀ t, p t ≠ e t)
    (c : Fin d → Fin d → ℝ) (hc : ∀ j i, 0 ≤ c j i)
    (hD : ∀ i, ∑ j, c j i ≤ D)
    (v : Fin n → Fin d → ℝ) (hv : ∀ t i, |v t i| ≤ 1)
    (hs : ∀ t i, i ≠ p t → i ≠ e t → v t i = 0)
    (he : ∀ t, |v t (e t)| ≤ c (p t) (e t)) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤
        1 + 2*G*(1+D) := by
  classical
  let a := fun (j : Fin d) t => if p t = j then |v t j|/2 else 0
  let b := fun (j : Fin d) t => if p t = j then |v t (e t)|/c j (e t)/2 else 0
  have hsmall (j : Fin d) (t : Fin n) :
      (0 ≤ a j t ∧ a j t ≤ 1/2) ∧ (0 ≤ b j t ∧ b j t ≤ 1/2) := by
    by_cases h : p t = j
    · subst j
      dsimp only [a,b]
      rw [if_pos rfl,if_pos rfl]
      have h0 := hc (p t) (e t)
      have h1 : |v t (e t)|/c (p t) (e t) ≤ 1 := by
        rcases h0.eq_or_lt with h2|h2
        · simp [← h2]
        rw [div_le_iff₀ h2,one_mul]
        exact he t
      exact ⟨⟨by positivity,by linarith [hv t (p t)]⟩,⟨by positivity,by linarith⟩⟩
    simp [a,b,h]
  choose s hsign hsum using fun j => hstar d n e (a j) (b j) (hsmall j)
  let A := fun (t : Fin n) (i : Fin d) => s i t * a i t
  let B := fun (j : Fin d) (t : Fin n) (i : Fin d) =>
    if e t = i then -(s j t * b j t) else 0
  let u := fun (t : Fin n) (i : Fin d) =>
    2 * (A t i + ∑ j, c j i * B j t i)
  have center (t : Fin n) : u t (p t) = s (p t) t * |v t (p t)| := by
    simp [u,A,B,a,Ne.symm (hne t)]
    ring
  have leaf (t : Fin n) : u t (e t) = -(s (p t) t * |v t (e t)|) := by
    have hcut : (∑ j, c j (e t) * B j t (e t)) = c (p t) (e t) * B (p t) t (e t) := by
      rw [Finset.sum_eq_single_of_mem (p t) (Finset.mem_univ _)]
      intro j _ hj
      simp [B,b,Ne.symm hj]
    dsimp only [u]
    rw [hcut]
    simp only [A,a,if_neg (hne t),B,b,if_pos rfl,if_true]
    rcases (hc (p t) (e t)).eq_or_lt with h0|h0
    · have heq := le_antisymm ((he t).trans (le_of_eq h0.symm)) (abs_nonneg _)
      simp [heq]
    field_simp
    ring
  have missing (t : Fin n) (i : Fin d) (h1 : i ≠ p t) (h2 : i ≠ e t) : u t i = 0 := by
    simp [u,A,B,a,Ne.symm h1,Ne.symm h2]
  have hu (t i) : |u t i| = |v t i| := by
    have h0 : |s (p t) t| = 1 := by
      rcases hsign (p t) t with h|h <;> simp [h]
    by_cases h1 : i = p t
    · subst i
      rw [center,abs_mul,h0,one_mul,abs_abs]
    by_cases h2 : i = e t
    · subst i
      rw [leaf,abs_neg,abs_mul,h0,one_mul,abs_abs]
    rw [missing t i h1 h2,hs t i h1 h2]
  have unique (t i j) (hi : u t i < 0) (hj : u t j < 0) : i = j := by
    have supp (k : Fin d) (hk : u t k < 0) : k = p t ∨ k = e t := by
      by_contra! hh
      exact (ne_of_lt hk) (missing t k hh.1 hh.2)
    rcases supp i hi with rfl'|rfl' <;> rcases supp j hj with rfl''|rfl'' <;>
      rw [rfl',rfl''] <;> try rfl
    all_goals
      subst i
      subst j
      first | rw [center] at hi; rw [leaf] at hj | rw [center] at hj; rw [leaf] at hi
      rcases hsign (p t) t with h|h <;> rw [h] at hi hj <;>
        linarith [abs_nonneg (v t (p t)),abs_nonneg (v t (e t))]
  refine prefix_two_sparse_controlled_signing v u hv hu unique _ ?_
  intro l r i
  let I := Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have hr : (∑ t ∈ I, ∑ j, c j i * B j t i) ≤ D * G := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hD i) hG)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hsum j l r).2 i) (hc j i)
  change (∑ t ∈ I, 2 * (A t i + ∑ j, c j i * B j t i)) ≤ _
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hl : (∑ t ∈ I, A t i) ≤ G := (hsum i l r).1
  linarith

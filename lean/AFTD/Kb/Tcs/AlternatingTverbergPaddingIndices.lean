import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_padding_indices

Topic: combinatorics   Node: ce63e0b4ee39

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For 2 ≤ m ≤ r and n > 0, prefix each period of m with r−m unused positions, including the last possibly empty partial period. The old sequence embeds in order, with a monotone left inverse, and every position in the last m residue classes comes from the corresponding old residue.
-/

set_option maxHeartbeats 1200000

/-- For 2 ≤ m ≤ r and n > 0, prefix each period of m with r−m unused positions, including the last possibly empty partial period. The old sequence embeds in order, with a monotone left inverse, and every position in the last m residue classes comes from the corresponding old residue. -/
theorem alternating_tverberg_padding_indices
    {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hr : m ≤ r) :
    ∃ (f : Fin n ↪o Fin (n+(n/m+1)*(r-m)))
      (π : Fin (n+(n/m+1)*(r-m)) → Fin n),
      Monotone π ∧ (∀ i, π (f i) = i) ∧
      ∀ (j : Fin (n+(n/m+1)*(r-m))) (i : Fin m),
        j.val % r = r-m+i.val → ∃ k, f k = j ∧ k.val % m = i.val := by
  classical
  let F : ℕ → ℕ := fun k => k + (k/m+1)*(r-m)
  have hF : StrictMono F := by
    intro a b hab
    have hdiv : a/m ≤ b/m := Nat.div_le_div_right hab.le
    have hgap := Nat.mul_le_mul_right (r-m) (Nat.add_le_add_right hdiv 1)
    dsimp only [F]
    omega
  let u : Fin n → Fin (F n) := fun k => ⟨F k.val, hF k.isLt⟩
  have hu : StrictMono u := by
    intro i j hij
    exact Fin.lt_def.mpr (hF (Fin.lt_def.mp hij))
  let f : Fin n ↪o Fin (F n) := OrderEmbedding.ofStrictMono u hu
  let S (j : Fin (F n)) := Finset.univ.filter (fun k : Fin n => f k ≤ j)
  let π : Fin (F n) → Fin n := fun j =>
    ⟨(S j).sup Fin.val,
      (Finset.sup_lt_iff (show (⊥ : ℕ) < n from hn)).mpr (fun k _ => k.isLt)⟩
  have hπ : Monotone π := by
    intro a b hab
    change (S a).sup Fin.val ≤ (S b).sup Fin.val
    apply Finset.sup_mono
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.mem_filter.mp hk).2 hab⟩
  have hleft (i : Fin n) : π (f i) = i := by
    apply Fin.ext
    change (S (f i)).sup Fin.val = i.val
    apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      have hki : f k ≤ f i := (Finset.mem_filter.mp hk).2
      exact Fin.le_def.mp (f.le_iff_le.mp hki)
    · have hi : i ∈ S (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact Finset.le_sup (f := Fin.val) hi
  refine ⟨f, π, hπ, hleft, ?_⟩
  intro j i he
  let a := j.val/r
  let k := i.val + m*a
  have hdiv : k/m = a := by
    dsimp only [k]
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt i.isLt, zero_add]
  have hpos : F k = j.val := by
    calc
      F k = i.val + m*a + (a+1)*(r-m) := by
        dsimp only [F]
        rw [hdiv]
      _ = (r-m+i.val) + (m+(r-m))*a := by ring
      _ = j.val := by
        rw [← he, Nat.add_sub_of_le hr]
        exact Nat.mod_add_div j.val r
  have hk : k < n := by
    apply hF.lt_iff_lt.mp
    rw [hpos]
    exact j.isLt
  refine ⟨⟨k, hk⟩, Fin.ext hpos, ?_⟩
  change (i.val + m*a) % m = i.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
